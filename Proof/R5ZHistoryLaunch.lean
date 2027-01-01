import R5ZHistoryLast
/-! §6.2 以给定实根和全早首费执行去链、插号、末降、复补，再执行投影及复补。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p z : ℕ} {A P : Stack} {H F V U : Forest} {s : List Key} {c l : Column}

theorem bit_formed : Formed (lastBit P l p H) ↔ Formed (forest P) ∧
    (∀ e ∈ l, Formed e.2) ∧ Formed H := by
  constructor
  · intro h
    cases h with
    | node nz all =>
      have t := all _ (List.mem_append.mpr (.inr List.mem_cons_self))
      exact ⟨.node (fun c m => nz _ (List.mem_append.mpr (.inl m)))
        (fun c m => all _ (List.mem_append.mpr (.inl m))),
        (fun e m => t _ (List.mem_append.mpr (.inl m))),t _ (by simp : (p,H) ∈ l ++ [(p,H)])⟩
  rintro ⟨b,h,k⟩
  cases b with
  | node n a =>
    refine .node ?_ ?_
    · intro c m;rcases List.mem_append.mp m with m|m
      · exact n c m
      rw [List.mem_singleton.mp m];simp
    intro c m v e
    rcases List.mem_append.mp m with m|m
    · exact a c m v e
    rw [List.mem_singleton.mp m] at e
    rcases List.mem_append.mp e with e|e
    · exact h v e
    rw [List.mem_singleton.mp e];exact k

theorem peel_formed (t : Formed F) (a : Peels A F H) : Formed H := by
  induction a with
  | empty => exact t
  | flat k _ => exact Protect.shorter_formed t k.prefix.subset
  | deep k _ _ ih =>
    obtain ⟨u,v,r⟩ := bit_formed.mp (Protect.shorter_formed t k.prefix.subset)
    exact bit_formed.mpr ⟨u,v,ih r⟩

theorem shifted_formed (w d : ℕ) (t : Formed F) : Formed (shift w d F) := by
  induction t with
  | node nz _ ih =>
    rw [Phys.shift_cols]
    refine .node ?_ ?_
    · intro c m; obtain ⟨b,q,rfl⟩ := List.mem_map.mp m
      simp [move,mapCol_eq_map,nz b q]
    intro c m v h
    obtain ⟨b,q,rfl⟩ := List.mem_map.mp m
    rw [move,mapCol_eq_map] at h
    obtain ⟨a,e,rfl⟩ := List.mem_map.mp h
    exact ih _ q a e

theorem nudged_formed (a : Nudge w s z F H) (t : Formed F) : Formed H := by
  induction a with
  | bare => exact bit_formed.mpr (bit_formed.mp t)
  | inner _ ih =>
    obtain ⟨u,v,r⟩ := bit_formed.mp t
    exact bit_formed.mpr ⟨u,v,ih r⟩

def Introduce (A : Stack) (c : Column) (s : List Key) (F V : Forest) : Prop :=
  ∃ B U, Peels (A ++ [c]) F B ∧
    Drops A.length s (receive A c s).length (shift A.length 1 B) U ∧ Closes (receive A c s) U V

theorem introduce_unique (A : Stack) (c : Column) (s : List Key) (t : Formed F) :
    ∃! V, Introduce A c s F V := by
  obtain ⟨B,b⟩ := peels_exist t (A ++ [c])
  obtain ⟨U,u,uy⟩ := drop_unique A.length s (receive A c s).length (shift A.length 1 B)
  have k := shifted_formed A.length 1 (peel_formed t b)
  have r : Formed U := by
    rcases u with e|⟨_,rfl⟩
    · exact nudged_formed e k
    exact k
  obtain ⟨J,j⟩ := r.close (receive A c s)
  refine ⟨J,⟨B,U,b,u,j⟩,?_⟩
  rintro Y ⟨B',U',b',u',j'⟩
  obtain rfl := b'.unique b
  obtain rfl := uy _ u'
  exact Protect.close_same j' j

theorem introduced (h : Sound (A ++ [c])) (er : Early A.length s) (n : Noninc s) (k : two < s)
    (a : Sealed (A ++ [c]) F) (t : Formed F) :
    ∃! V, Introduce A c s F V ∧ V ≤ shift A.length 1 F ∧
      ∀ W, Closes (A ++ [c]) (project A.length V) W ↔ W = F := by
  obtain ⟨V,g,r⟩ := introduce_unique A c s t
  refine ⟨V,⟨g,?_⟩,fun _ y => r _ y.1⟩
  obtain ⟨_,_,b,u,v⟩ := g
  have y := restore_after (insertion h er n k) b u v a t
  exact ⟨land_upper u (b.close a) v (received h er n k a),fun _ =>
    ⟨fun q => Protect.close_same q y,fun e => e.symm ▸ y⟩⟩

/-- 原位选段的完整式 Π(T(F)) = F。闭合只在插号前检查一次。 -/
theorem native_introduced {E : Forest} {o : ColAddr} (std : IsStd E) (get : E.colAt o = some c)
    (sub : F.cols ⊆ (Phys.body E o).cols) (er : Early (visible E o).length s) (n : Noninc s)
    (k : two < s) (a : Sealed (visible E o ++ [c]) F) :
    let X := visible E o
    ∃! V, Introduce X c s F V ∧ V ≤ shift X.length 1 F ∧
      ∀ W, Closes (X ++ [c]) (project X.length V) W ↔ W = F := by
  have st := actual_stack ((Tree.mem_colAddrs_iff _ _).mpr (Option.isSome_iff_exists.mpr ⟨_,get⟩))
  exact introduced (st.sound (std_inL std).1 get) er n k a
    (Protect.shorter_formed (Protect.native_body_formed (std_inL std).2.1 o) sub)

end R5Z.History
