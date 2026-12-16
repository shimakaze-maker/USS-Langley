# Figueroa to Charles V: 6 September 1534

Review files for [Cyphersolver issue #2194](https://github.com/dbourdeau/cyphersolver/issues/2194), **not** a reading of the 4 July 1548 target itself. Source: [PARES 3665816](https://pares.cultura.gob.es/ParesBusquedas20/catalogo/description/3665816), AGS EST,LEG,1367,149–150, ff. 281r–284v. The TSVs are text, not archive images. Credit: @shimakaze-maker, with Codex assistance for the working transcription and reading.

- `cipher.tsv`: 182 cipher lines in folio/line order, one whitespace-delimited label per sign; preserves uncertain labels with a trailing question mark.
- `key.tsv`: the **working** sign-to-value map, not a transcription of a single published chart.
- `alignment.tsv`: 1,130 word spans and their sign labels, values, working reading and confidence.
- `evidence.tsv`: selected comparisons; `reading.txt`, `parallels.tsv`, and `replay.py` allow the alignment to be regenerated.
- Run `python3 replay.py` in this directory; it regenerates the outputs and reports the counts. Compare the regenerated alignment with the committed one if checking a replay. Replaying verifies consistency, not the original image transcription or an independent word segmentation.

## Word counts by key provenance

The **1,102** sure word rows split into the following mutually exclusive groups (local assignments take priority over additional published mappings when both occur):

| Class | Word rows |
| --- | ---: |
| All non-null labels can be matched to [Tomokiyo's Charles V / Figueroa chart](https://cryptiana.web.fc2.com/code/CharlesV1534.jpg) | 1,028 |
| At least one additional mapping attributed in the working key to [Luo, Cifrario 2, p. 611](https://roderic.uv.es/items/a2960c8e-c6e0-496d-a379-c6bbcb1d5060), none of the local assignments below | 55 |
| At least one context-assigned or locally distinguished mapping | 19 |
| Not counted as sure (27 probable + 1 open) | 28 |

Exact grouping of the sure rows: local labels `.9`, `wave`, `aq-tail`; Luo-attributed additions `14`, `up`, `m+`, `30` (including `14=e`; do not count it as the published Tomokiyo mapping); the other sure non-null labels are chart matches. The chart matches are by glyph and value, not by the ASCII working labels. The counts hold the transcription, 64 candidate nulls, word segmentation and the working orthographic normalization fixed. They are **not** a blind Tomokiyo-only decryption, nor a claim that the chart alone establishes word boundaries or historical identifications. The reported 1,102/1,130 is provisional until independent sign-by-sign review.