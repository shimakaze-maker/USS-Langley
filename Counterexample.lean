import Std

namespace MSTCounterexample

-- Vertices A, B, C, D are numbered 0, 1, 2, 3.
abbrev Vertex := Fin 4
abbrev Edge := Fin 5

-- The graph is undirected. An edge is listed once, in either orientation.
def endpoints : Edge → Vertex × Vertex
  | 0 => (0, 1) -- AB
  | 1 => (1, 2) -- BC
  | 2 => (2, 3) -- CD
  | 3 => (0, 2) -- AC
  | 4 => (1, 3) -- BD

def weight : Edge → Int
  | 0 => -3
  | 1 => 1
  | 2 => -3
  | 3 => 2
  | 4 => 2

def joins (e : Edge) (u v : Vertex) : Bool :=
  endpoints e == (u, v) || endpoints e == (v, u)

def follows (edges : List Edge) (vertices : List Vertex) : Bool :=
  let steps := vertices.zip (vertices.drop 1)
  edges.length == steps.length &&
    ((edges.zip steps).all fun (e, (u, v)) => joins e u v)

def tree : List Edge := [0, 1, 2]

def totalWeight (edges : List Edge) : Int := (edges.map weight).sum

-- The tree is a line, with edge i joining vertex i to vertex i + 1.
def treePath (u v : Vertex) : List Edge :=
  tree.filter fun e => min u.val v.val ≤ e.val && e.val < max u.val v.val

def testFires : Bool :=
  (List.finRange 5).any fun e =>
    !tree.contains e &&
      totalWeight (treePath (endpoints e).1 (endpoints e).2) + weight e < 0

-- This path uses exactly the tree's three edges and spans all four vertices.
theorem tree_path :
    follows tree [0, 1, 2, 3] = true ∧
    ([0, 1, 2, 3] : List Vertex).Nodup := by decide

-- A five-bit mask represents an arbitrary edge subset.
-- Spanning trees on four vertices are among the subsets of size three.
def edgeSubset (mask : Fin 32) : List Edge :=
  (List.finRange 5).filter fun e => mask.val.testBit e.val

theorem tree_weight : totalWeight tree = -5 := by decide

theorem tree_uniquely_minimal :
    ∀ mask : Fin 32, (edgeSubset mask).length = 3 → edgeSubset mask ≠ tree →
      totalWeight tree < totalWeight (edgeSubset mask) := by decide

-- The two non-tree edges close the paths A-B-C and B-C-D, respectively.
theorem fundamental_cycles :
    follows (treePath 0 2) [0, 1, 2] = true ∧ joins 3 2 0 = true ∧
    totalWeight [0, 1, 3] = 0 ∧
    follows (treePath 1 3) [1, 2, 3] = true ∧ joins 4 3 1 = true ∧
    totalWeight [1, 2, 4] = 0 := by decide

theorem test_misses : testFires = false := by decide

-- A-B-D-C-A is a simple cycle with negative total weight.
theorem negative_cycle :
    follows [0, 4, 2, 3] [0, 1, 3, 2, 0] = true ∧
    ([0, 1, 3, 2] : List Vertex).Nodup ∧
    totalWeight [0, 4, 2, 3] = -2 := by decide

end MSTCounterexample
