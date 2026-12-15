import Target

private def SunCycle.value (i : Fin 4) : ℤ := ![2, 3, 4, 6] i

private def SunCycle.Valid (f : Fin 4 → Fin 4) : Prop :=
  Function.Injective f →
    ¬ ((Function.Injective fun i => SunCycle.value (f i) -
          SunCycle.value (f (finRotate 4 i))) ∧
       (Function.Injective fun i => SunCycle.value (f i) *
          SunCycle.value (f (finRotate 4 i))))

private theorem SunCycle.obstruction (f : Fin 4 → Fin 4) : SunCycle.Valid f := by
  have check (a b c d : Fin 4) : SunCycle.Valid ![a,b,c,d] := by
    unfold SunCycle.Valid
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  have h : f = ![f 0, f 1, f 2, f 3] := by
    ext i
    fin_cases i <;> rfl
  exact h ▸ check (f 0) (f 1) (f 2) (f 3)

private theorem SunCycle.index_of_member {x : ℝ}
    (hx : x ∈ ({2, 3, 4, 6} : Finset ℝ)) :
    ∃ i : Fin 4, x = (SunCycle.value i : ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨0, by norm_num [SunCycle.value]⟩
  · exact ⟨1, by norm_num [SunCycle.value]⟩
  · exact ⟨2, by norm_num [SunCycle.value]⟩
  · exact ⟨3, by norm_num [SunCycle.value]⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  let A : Finset ℝ := {2, 3, 4, 6}
  have cardA : A.card = 4 := by
    norm_num [A, Finset.card_insert_of_notMem, Finset.mem_insert]
  have positiveA (x : ℝ) (hx : x ∈ A) : 0 < x := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  have hnonsym : ¬ (A.card = 4 ∧ ∃ s t : ℝ,
      ∀ x : ℝ, x ∈ A ↔ x = s ∨ x = -s ∨ x = t ∨ x = -t) := by
    rintro ⟨_, s, t, hst⟩
    have hs := positiveA s ((hst s).mpr (Or.inl rfl))
    have hns := positiveA (-s) ((hst (-s)).mpr (Or.inr (Or.inl rfl)))
    linarith
  obtain ⟨a, hd, hp⟩ := h A (by omega) (fun x hx => (positiveA x hx).ne') hnonsym
  have toFour (n : ℕ) (hn : n = 4) (a : Fin n ≃ {x : ℝ // x ∈ A})
      (hd : Function.Injective fun i : Fin n => (a i).val - (a (finRotate n i)).val)
      (hp : Function.Injective fun i : Fin n => (a i).val * (a (finRotate n i)).val) :
      ∃ a : Fin 4 ≃ {x : ℝ // x ∈ A},
        (Function.Injective fun i : Fin 4 => (a i).val - (a (finRotate 4 i)).val) ∧
        (Function.Injective fun i : Fin 4 => (a i).val * (a (finRotate 4 i)).val) := by
    subst n
    exact ⟨a, hd, hp⟩
  obtain ⟨a, hd, hp⟩ := toFour A.card cardA a hd hp
  have hex (i : Fin 4) : ∃ j : Fin 4, (a i).val = (SunCycle.value j : ℝ) :=
    SunCycle.index_of_member (a i).property
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    apply a.injective
    apply Subtype.ext
    rw [hf i, hf j, hij]
  apply SunCycle.obstruction f hinj
  constructor
  · intro i j he
    apply hd
    simpa only [hf, Int.cast_sub] using congrArg (fun z : ℤ => (z : ℝ)) he
  · intro i j he
    apply hp
    simpa only [hf, Int.cast_mul] using congrArg (fun z : ℤ => (z : ℝ)) he
