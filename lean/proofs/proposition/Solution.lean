-- trureturing-ref: 6849a252a6de5d20761c387a947fcf23abd61f6c
import Target
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette

open SimpleGraph D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette

private lemma avoids {a b n : ℕ} (χ : TopEdgeLabeling (Fin n) (Fin 4))
    (c : Fin 4) (f : DoubleStarVertices a b ↪ Fin n)
    (edge : ∀ u v, (doubleStar a b).Adj u v →
      (if h : f u ≠ f v then χ.get (f u) (f v) h else 0) ≠ c) :
    HasCopy (doubleStar a b) χ := by
  refine ⟨c,f,map_le_iff_le_comap.mpr ?_⟩
  intro u v h
  have ne := f.injective.ne h.ne
  refine ((χ.labelGraph c).compl_adj _ _).mpr ⟨ne,?_⟩
  intro adj
  obtain ⟨_,eq⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp adj
  exact edge u v h (by rw [dite_eq_left ne,eq])

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨p,_,_,_,_,ha,hab,size,⟨χ,obstruction⟩,starBound,_⟩ := (result 4 le_rfl).2 0
  refine ⟨4,_,_,p^2,le_rfl,ha,hab,size.le,?_,?_⟩
  · intro color
    let lab : TopEdgeLabeling (Fin (p^2)) (Fin 4) :=
      EdgeLabeling.mk (fun x y _ => color.val x y) (fun x y _ => color.property y x)
    obtain ⟨c,f,hf⟩ := starBound lab
    refine ⟨c,f,fun i h => ?_⟩
    have adj : (star _).Adj none (some i) := starGraph_adj.mpr ⟨by simp,Or.inl rfl⟩
    have e := map_le_iff_le_comap.mp hf adj
    exact (((lab.labelGraph c).compl_adj _ _).mp e).2
      ((TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨f.injective.ne adj.ne,h⟩)
  · let col (x y : Fin (p^2)) : Fin 4 := if h : x ≠ y then χ.get x y h else 0
    have symm : ∀ x y, col x y = col y x := by
      intro x y
      by_cases ne : x = y
      · rw [ne]
      unfold col
      rw [dite_eq_left ne,dite_eq_left (Ne.symm ne)]
      exact EdgeLabeling.get_comm _ _ _
    refine ⟨⟨col,symm⟩,?_⟩
    rintro ⟨c,f,mid,left,right⟩
    apply obstruction
    apply avoids χ c f
    intro u v h
    change col (f u) (f v) ≠ c
    rcases u with (u | i | i) <;> rcases v with (v | j | j)
    · cases u <;> cases v
      · exact (h rfl).elim
      · exact mid
      · rw [symm]
        exact mid
      · exact (h rfl).elim
    · change u = false at h
      subst u
      exact left j
    · change u = true at h
      subst u
      exact right j
    · change v = false at h
      subst v
      rw [symm]
      exact left i
    · exact False.elim h
    · exact False.elim h
    · change v = true at h
      subst v
      rw [symm]
      exact right i
    · exact False.elim h
    · exact False.elim h
