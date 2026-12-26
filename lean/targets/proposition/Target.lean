import Mathlib

open scoped BigOperators

/-- Li–Scholin–Zhang, arXiv:2612.27125v1, §5, PDF p. 10.
One state has both properties of Theorem 2 and the maximally mixed qubit
marginal explicitly specified for those examples in the next paragraph. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    let Site := Fin (m + 1)
    let bob : Site := 0
    let Cut := {S : Finset Site // S.Nonempty ∧ (Finset.univ \ S).Nonempty}
    let Block := fun S : Finset Site => {i : Site // i ∈ S}
    let Word := fun size : Site → ℕ => (i : Site) → Fin (size i)
    let BlockWord := fun (S : Finset Site) (size : Site → ℕ) =>
      (i : Block S) → Fin (size i.1)
    let restrict := fun (S : Finset Site) (size : Site → ℕ) (x : Word size)
      (i : Block S) => x i.1
    let box := fun (s o : Site → ℕ) (S : Finset Site) =>
      BlockWord S s → BlockWord S o → ℝ
    let validBox := fun (s o : Site → ℕ) (S : Finset Site) (r : box s o S) =>
      (∀ x a, 0 ≤ r x a) ∧
      (∀ x, (∑ a : BlockWord S o, r x a) = 1)
    let withinBlockNS := fun (s o : Site → ℕ) (S : Finset Site) (r : box s o S) =>
      ∀ (T : Finset (Block S)) (x y : BlockWord S s) (b : BlockWord S o),
        (∀ i ∈ T, x i = y i) →
        (∑ a : BlockWord S o, if T.filter (fun i => a i = b i) = T
          then r x a else 0) =
          ∑ a : BlockWord S o, if T.filter (fun i => a i = b i) = T
            then r y a else 0
    let mixture := fun (s o : Site → ℕ) (allowedCut : Cut → Prop)
        (requireNS : Prop) (p : Word s → Word o → ℝ) =>
      ∃ (count : ℕ) (weight : Fin count → ℝ) (cut : Fin count → Cut)
        (left : (h : Fin count) → box s o (cut h).1)
        (right : (h : Fin count) → box s o (Finset.univ \ (cut h).1)),
        (∀ h, 0 ≤ weight h) ∧ (∑ h : Fin count, weight h) = 1 ∧
        (∀ h, allowedCut (cut h)) ∧
        (∀ h, validBox s o (cut h).1 (left h) ∧
          validBox s o (Finset.univ \ (cut h).1) (right h)) ∧
        (requireNS → ∀ h, withinBlockNS s o (cut h).1 (left h) ∧
          withinBlockNS s o (Finset.univ \ (cut h).1) (right h)) ∧
        ∀ x a, p x a = ∑ h : Fin count,
          weight h *
            left h (restrict (cut h).1 s x) (restrict (cut h).1 o a) *
            right h (restrict (Finset.univ \ (cut h).1) s x)
              (restrict (Finset.univ \ (cut h).1) o a)
    ∃ q : ℕ, 2 ≤ q ∧
      let d : Site → ℕ := fun i => if i = bob then 2 else q
      let env := Finset.univ \ ({bob} : Finset Site)
      let stitch := fun (b : Fin (d bob)) (a : BlockWord env d) (i : Site) =>
        if hi : i = bob then Fin.cast (congrArg d hi.symm) b
        else a ⟨i, by simpa [env] using hi⟩
      ∃ ψ : Word d → ℂ,
        (∑ a : Word d, Complex.normSq (ψ a)) = 1 ∧
        (∀ c : Cut,
          ¬ ∃ (u : BlockWord c.1 d → ℂ)
              (v : BlockWord (Finset.univ \ c.1) d → ℂ),
            ∀ a, ψ a = u (restrict c.1 d a) *
              v (restrict (Finset.univ \ c.1) d a)) ∧
        (∀ b c : Fin (d bob),
          (∑ a : BlockWord env d, ψ (stitch b a) * star (ψ (stitch c a))) =
            (if b = c then (1 / 2 : ℂ) else 0)) ∧
        (∀ (s o : Site → ℕ), (∀ i, 0 < s i) → (∀ i, 0 < o i) →
          ∀ E : (i : Site) → Fin (s i) → Fin (o i) → Matrix (Fin (d i)) (Fin (d i)) ℂ,
            (∀ i x a, ∃ R : Matrix (Fin (d i)) (Fin (d i)) ℂ,
              E i x a = R.conjTranspose * R) →
            (∀ i x, (∑ a : Fin (o i), E i x a) = 1) →
            mixture s o (fun c => c.1 = {bob}) False (fun x a =>
              Complex.re (∑ u : Word d, ∑ v : Word d,
                star (ψ u) * (∏ i : Site, E i (x i) (a i) (u i) (v i)) * ψ v))) ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ (s : Site → ℕ), (∀ i, 0 < s i) ∧
            ∃ basis : (i : Site) → Fin (s i) → Fin (d i) → Fin (d i) → ℂ,
              (∀ (i : Site) (x : Fin (s i)) (a b : Fin (d i)),
                (∑ j : Fin (d i), star (basis i x a j) * basis i x b j) =
                  (if a = b then (1 : ℂ) else 0)) ∧
              let p := fun (x : Word s) (a : Word d) =>
                Complex.normSq (∑ j : Word d,
                  (∏ i : Site, star (basis i (x i) (a i) (j i))) * ψ j)
              ∀ (t : ℝ), ε ≤ t → t ≤ 1 →
                ∀ r : Word s → Word d → ℝ,
                  mixture s d (fun _ => True) True r →
                  ∃ x a, p x a < t * r x a)
