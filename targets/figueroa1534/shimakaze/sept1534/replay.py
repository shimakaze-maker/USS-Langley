"""Align the reader's segmentation with the entire cipher. No images or network needed."""
import csv
import re
import sys
import unicodedata
from collections import Counter
from pathlib import Path

shared = Path(__file__).resolve().parent


def rows(root, name):
    with (root / name).open(encoding='utf-8') as f:
        yield from csv.DictReader(f, delimiter='\t')


def normalized(w):
    clean = unicodedata.normalize('NFD', w.lower())
    return ''.join(c for c in clean if c.isalpha()).replace('v','u').replace('j','i')


def replay(root, folio, check, extra=False):
    key = {r['sign']:r['value'] for r in rows(shared, 'key.tsv')}
    if extra:
        for r in rows(root, 'extra.tsv'):
            assert r['sign'] not in key
            key[r['sign']] = r['value']
    tokens = []
    decode = ['# line\tsigns\tvalues']
    nulls = ['location\tsign\tunderlying_value']
    line_totals = Counter()
    for r in rows(root, 'cipher.tsv'):
        line = r['line']
        assert line not in line_totals
        values = []
        for i, x in enumerate(r['signs'].split(), 1):
            loc = f'{line}.{i:02}'
            sign = x.rstrip('?')
            val = key[sign]
            line_totals[line] += 1
            if val == 'NULL':
                raw = 'Ø' + ('?' if '?' in x else '')
                nulls.append('\t'.join([loc, x, key['.7' if sign == '.7x' else sign[1:]]]))
            else:
                raw = '['+x+']' if val=='?' else val.rstrip('?')+('?' if '?' in val+x else '')
                tokens.append((loc, x, raw))
            values.append(raw)
        decode.append('\t'.join([line, r['signs'], ' '.join(values)]))

    p = sure = nwords = good = 0
    ledger = ['from\tto\tsigns\tvalues\treading\tstatus']
    sections, cipher_only = [], []
    for line in (root/'reading.txt').read_text(encoding='utf-8').splitlines():
        if not line or line.startswith('#'):
            continue
        out, cipher = [], []
        for word in re.findall(r'\{[^}]*\}|\S+',line):
            if word.startswith('{'):
                assert word.endswith('}')
                out.append("⟨"+word[1:-1]+"⟩")
                continue
            term, sep, number = word.rstrip('.,').partition('=')
            stop = word[len(word.rstrip('.,')):]
            n = int(number) if sep else len(normalized(term).replace('ll','l'))
            span = tokens[p:p+n]
            assert len(span)==n and n>0
            loc, sg, vals = zip(*span)
            p += n
            nwords += 1
            if term.startswith('['):
                term = '['+' '.join(sg)+']'
                status = 'open'
            elif sep:
                term += '[?]'
                status = 'probable'
            else:
                assert '?' not in ''.join(sg) and '?' not in ''.join(vals) and normalized(term)==normalized(''.join(vals)), (loc,term,vals)
                status = 'sure'
                sure += n
                good += 1
            out.append(term+stop)
            cipher.append(term+stop)
            ledger.append('\t'.join([loc[0],loc[-1],' '.join(sg),' '.join(vals),term,status]))
        sections.append(' '.join(out))
        if cipher:
            cipher_only.append(' '.join(cipher))
    assert p==len(tokens), (p,len(tokens))
    total = sum(line_totals.values())
    assert p + len(nulls)-1 == total
    report = [f'{folio}. {len(line_totals)} cipher lines, {total} marks, {total-p} apparent nulls.',
              f'Strict signs {sure}/{p} ({sure/p:.2%}), including nulls in denominator {sure}/{total} ({sure/total:.2%}).',
              f'Strict words {good}/{nwords} ({good/nwords:.2%}). Clear writing excluded throughout.']
    for name,data in [('alignment.tsv',ledger),('decode.tsv',decode),('nulls.tsv',nulls),
                      ('spanish.txt',sections),('cipher-only.txt',cipher_only),('counts.txt',report)]:
        content = '\n'.join(data)+'\n'
        if check:
            assert (root/name).read_text(encoding='utf-8')==content, name
        else:
            (root/name).write_text(content,encoding='utf-8')
    print(*report, sep='\n')

    return key


if __name__ == '__main__':
    key = replay(shared, '281r–284v', '--check' in sys.argv)
    # Earlier spot checks only. Both companion sheets were visible.
    for r in rows(shared, 'parallels.tsv'):
        plain = ''.join(key[x] for x in r['signs'].split())
        assert plain == r['plaintext'], (r['PARES'],plain)
        print(r['PARES'],plain)
