namespace Merkle

variable {α : Type} (H : α → α → α)

inductive Tree (α : Type) where
  | leaf (x : α)
  | node (l r : Tree α)

def root : Tree α → α
  | .leaf x => x
  | .node l r => H (root l) (root r)

/-- One step of a proof: the side we go down, and the hash of the other side. -/
inductive Step (α : Type) where
  | left (sibling : α)
  | right (sibling : α)

/-- Rebuild the root from a leaf and a path (listed from the root to the leaf). -/
def compute (x : α) : List (Step α) → α
  | [] => x
  | .left s :: p => H (compute x p) s
  | .right s :: p => H s (compute x p)

/-- `Path t x p` : in tree `t`, following `p` reaches the leaf `x`. -/
inductive Path : Tree α → α → List (Step α) → Prop where
  | here (x) : Path (.leaf x) x []
  | left {l r x p} : Path l x p → Path (.node l r) x (.left (root H r) :: p)
  | right {l r x p} : Path r x p → Path (.node l r) x (.right (root H l) :: p)

theorem completeness {t x p} (h : Path H t x p) : compute H x p = root H t := by
  induction h with
  | here => rfl
  | left _ ih => simp [compute, root, ih]
  | right _ ih => simp [compute, root, ih]

/-- Two paths take the same turns. -/
def sameShape : List (Step α) → List (Step α) → Prop
  | [], [] => True
  | .left _ :: p, .left _ :: q => sameShape p q
  | .right _ :: p, .right _ :: q => sameShape p q
  | _, _ => False

/-- If `H` has no collisions, two paths of the same shape with the same result
    carry the same leaf and the same siblings. -/
theorem binding (hH : ∀ a b c d, H a b = H c d → a = c ∧ b = d)
    (x y : α) (p q : List (Step α)) (hs : sameShape p q)
    (h : compute H x p = compute H y q) : x = y ∧ p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact ⟨h, rfl⟩
    | cons b q => cases b <;> simp [sameShape] at hs
  | cons a p ih =>
    cases q with
    | nil => cases a <;> simp [sameShape] at hs
    | cons b q =>
      cases a <;> cases b <;> simp [sameShape] at hs
      · have ⟨h1, h2⟩ := hH _ _ _ _ h
        have ⟨e1, e2⟩ := ih q hs h1
        exact ⟨e1, by rw [e2, h2]⟩
      · have ⟨h1, h2⟩ := hH _ _ _ _ h
        have ⟨e1, e2⟩ := ih q hs h2
        exact ⟨e1, by rw [e2, h1]⟩

/-- Soundness: a proof accepted against the root of `t` shows the real leaf. -/
theorem soundness (hH : ∀ a b c d, H a b = H c d → a = c ∧ b = d)
    {t x p} (h : Path H t x p) (y : α) (q : List (Step α)) (hs : sameShape p q)
    (hv : compute H y q = root H t) : y = x := by
  have e := (completeness H h).trans hv.symm
  exact (binding H hH x y p q hs e).1.symm

/-- Walk down two paths and return the first pair of different inputs
    that `H` sends to the same value. -/
def findCollision [DecidableEq α] (x y : α) :
    List (Step α) → List (Step α) → Option ((α × α) × (α × α))
  | .left s :: p, .left t :: q =>
    if compute H x p = compute H y q ∧ s = t then findCollision x y p q
    else some ((compute H x p, s), (compute H y q, t))
  | .right s :: p, .right t :: q =>
    if s = t ∧ compute H x p = compute H y q then findCollision x y p q
    else some ((s, compute H x p), (t, compute H y q))
  | _, _ => none

/-- No assumption on `H`: if two different openings of the same shape give the
    same result, `findCollision` returns an actual collision. -/
theorem findCollision_spec [DecidableEq α] (x y : α) (p q : List (Step α))
    (hs : sameShape p q) (h : compute H x p = compute H y q)
    (hne : ¬(x = y ∧ p = q)) :
    ∃ a b c d, findCollision H x y p q = some ((a, b), (c, d)) ∧
      H a b = H c d ∧ ¬(a = c ∧ b = d) := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact absurd ⟨h, rfl⟩ hne
    | cons b q => cases b <;> simp [sameShape] at hs
  | cons a p ih =>
    cases q with
    | nil => cases a <;> simp [sameShape] at hs
    | cons b q =>
      cases a with
      | left s =>
        cases b with
        | right t => simp [sameShape] at hs
        | left t =>
          simp only [sameShape] at hs
          simp only [compute] at h
          by_cases hc : compute H x p = compute H y q ∧ s = t
          · have hne' : ¬(x = y ∧ p = q) := fun e => hne ⟨e.1, by rw [e.2, hc.2]⟩
            obtain ⟨a, b, c, d, hf, hr⟩ := ih q hs hc.1 hne'
            exact ⟨a, b, c, d, by simp only [findCollision, ite_eq_left hc]; exact hf, hr⟩
          · exact ⟨_, _, _, _, by simp only [findCollision, ite_eq_right hc], h, hc⟩
      | right s =>
        cases b with
        | left t => simp [sameShape] at hs
        | right t =>
          simp only [sameShape] at hs
          simp only [compute] at h
          by_cases hc : s = t ∧ compute H x p = compute H y q
          · have hne' : ¬(x = y ∧ p = q) := fun e => hne ⟨e.1, by rw [e.2, hc.1]⟩
            obtain ⟨a, b, c, d, hf, hr⟩ := ih q hs hc.2 hne'
            exact ⟨a, b, c, d, by simp only [findCollision, ite_eq_left hc]; exact hf, hr⟩
          · exact ⟨_, _, _, _, by simp only [findCollision, ite_eq_right hc], h, hc⟩

end Merkle
