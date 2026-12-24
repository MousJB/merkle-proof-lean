import MerkleProof

/-! Small runs on `Nat`. The hashes here are toys, chosen to be easy to follow.
    Each `#guard` is checked when the file is built. -/

open Merkle

def H (a b : Nat) : Nat := 31 * a + 7 * b

def t : Tree Nat := .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 4))

/-- Proof for the leaf `2`: go left, then right. -/
def p : List (Step Nat) := [.left (H 3 4), .right 1]

-- The honest proof rebuilds the root.
#guard compute H 2 p == root H t

-- A wrong leaf is rejected.
#guard compute H 9 p != root H t

-- A wrong sibling is rejected.
#guard compute H 2 [.left (H 3 4), .right 5] != root H t

-- With a weak hash (addition), a fake leaf is accepted,
-- and `findCollision` returns the two colliding inputs.
def add (a b : Nat) : Nat := a + b

#guard compute add 2 [.right 5] == compute add 3 [.right 4]
#guard findCollision add 2 3 [.right 5] [.right 4] == some ((5, 2), (4, 3))
