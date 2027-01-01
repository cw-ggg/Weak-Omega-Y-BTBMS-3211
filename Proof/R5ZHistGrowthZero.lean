import R5ZHistGrowthBill
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

/-- 无须再验投影后是否够高。整首段出现已强制首截为空。 -/
theorem paid_zero (g : Protect.Port) (R : Stack) (r : bill g.x g.s <+: priceRow g.start.z a) :
    Protect.beta g (forest (a::R)) = Tree.empty := by
  have stop : ¬ Protect.ahead g g.start (tokens a) := by
    obtain ⟨T,y⟩ := r
    intro h
    apply h.2
    refine ⟨tokens (rebuild g.start.z T),?_⟩
    rw [← tokens_append,Protect.receipt,← show rebuild g.start.z (bill g.x g.s ++ T) =
      rebuild g.start.z (bill g.x g.s) ++ rebuild g.start.z T from List.map_append,y,rebuild_relative]
  rw [Protect.beta,Protect.clipped]
  change Protect.decodeRows (Guard.finish _ (Protect.trim g g.start (tokens a :: _))) = _
  rw [Protect.trim_cons,if_neg stop];rfl

theorem project_zero (g j : Protect.Port) (x : g.x = w) (y : j.x = w+1) (s : j.s = g.s)
    (f : Formed V) (front : ∀ a R, V.cols = a::R → Above (w+1) g.s (w+1+1) a)
    (cl : Closes A (project w V) G) (zero : Protect.beta j V = Tree.empty) :
    Protect.beta g G = Tree.empty := by
  by_cases empty : G = Tree.empty
  · rw [empty];exact le_antisymm (Protect.beta_le _ _) (empty_le_D3 _)
  have er : Early w g.s := x ▸ g.early
  have old {b : Column} {T : Stack} (e : V = forest (b::T)) :
      bill (w+1) g.s <+: priceRow (w+1+1) b ∧
      tokens (bill (w+1) g.s) < tokens (priceRow (w+1+1) b) := by
    have u : Above j.x j.s j.start.z b := by rw [Protect.Port.start,y,s];exact front b T (congrArg Tree.cols e)
    rw [e] at zero
    have q := And.intro ((zero_cut j u T).mp zero) (Protect.over_first u)
    rwa [Protect.Port.start,y,s] at q
  obtain ⟨P,l,p,J,q,H,c,R,v,last,k⟩ := last_origin f (.inr cl) empty
  obtain ⟨K,_,_,fin⟩ := finish_split k
  obtain ⟨T,rfl,_⟩ := fin.split
  cases P with
  | nil =>
    apply paid_zero
    rw [Protect.Port.start,x]
    obtain ⟨a,r⟩ := old (b := move w 1 l ++ (q,H)::c) (T := R) v
    exact front_transfer er last a r
  | cons b P =>
    apply paid_zero
    rw [Protect.Port.start,x]
    exact lower_bill er (old (b := move w 1 b) (T := P.map (move w 1) ++ (move w 1 l ++ (q,H)::c)::R) v).1

theorem received_high (o : Current A b D) (d : Draw A.length b s D [] R V) :
    ∀ a T, V.cols = a::T → Above (A.length+1) s (A.length+1+1) a := by
  intro a T e
  have r := d.high
  rw [List.length_nil,Nat.add_zero,shift_zero] at r
  exact rows_band (d.fit o.fit).2 (by rw [r];exact scanned _ _ _) [] _ _ e

theorem empty_fixed (g : Protect.Port) (A : Stack) : Protect.Protected g A Tree.empty Tree.empty := by
  change Closes A (Protect.beta g Tree.empty) _
  rw [le_antisymm (Protect.beta_le _ _) (empty_le_D3 _)]
  exact .empty

/-- 正文 (6.1) 在空前段时直接给相邻坐标所需的保护。 -/
theorem direct_empty (o : Current A b D) (d : Draw A.length b s D [] R V)
    (j : Protect.Port) (y : j.x = A.length+1) (u : j.s = s)
    (direct : Protect.beta j V ≤ shift A.length 1 (forest []))
    (g : Protect.Port) (x : g.x = A.length) (r : g.s = s)
    (cl : Closes (A ++ [b]) (project A.length V) G) :
    Protect.Protected g (A ++ [b]) G (forest []) := by
  change Closes _ (Protect.beta g G) _
  rw [project_zero g j x y (u.trans r.symm) (d.formed o.fit.1) (r.symm ▸ received_high o d) cl
    (le_antisymm direct (empty_le_D3 _))]
  exact .empty

end R5Z.HistGrowth
