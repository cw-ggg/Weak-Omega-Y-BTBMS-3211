import R5ZZoneBTRunSkip

/-! 在每一片内沿双裸连续剥离，最后的普通值来自原字母普通扫描或为空。 -/
set_option maxHeartbeats 1900000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
variable {p r : ℕ} {d : Forest} {c : Column} {cs : List Column} {s : Stack} {x y : Cut}

theorem peel_back (h : Admission x y d) (z : Context d s (c::cs)) (g : trigger true c = some p) :
    let w := peel (s.length+1) p (c :: segment p cs)
    putLayer (s.length+1) p w = c :: segment p cs ∧
      (w.val = .empty ∨ w.val ∈ scan (s.length+1) (c::cs)) := by
  induction cs using (measure List.length).wf.induction generalizing c s with
  | h cs ih =>
    rcases trigger_iff.mp g with rfl|⟨_,rfl⟩
    · dsimp only
      rw [peel_cons,if_neg (show bare p ≠ pair p by simp [bare,pair,lowRoot])]
      refine ⟨plain_fix h z,.inr ?_⟩
      rw [unfold_scan];exact List.mem_cons_self
    let bs := segment (p+1) cs
    let ts := cs.dropWhile (stays (p+1))
    let u := s ++ (pair p::bs).map R5ZSupportBT.whole
    have eq : bs ++ ts = cs := List.takeWhile_append_dropWhile
    have hi : ∀ a ∈ bs, stays (p+1) a = true := fun _ m => in_segment m
    have zz : Context d s (pair p::(bs ++ ts)) := by rw [eq];exact z
    have back := kid_back h zz hi
    have k : segment p cs = bs ++ segment p ts := cut _ _
    have exit : Exit (p+1) ts := exit_drop _ _
    have ex : Exit (p+1) (segment p ts) := by
      revert exit;generalize ts = ns;intro exit
      cases ns with
      | nil => exact exit
      | cons a ns =>
        rw [segment,List.takeWhile_cons];split
        · exact exit
        intro q m;contradiction
    obtain ⟨firstCut,rest⟩ := split_segment hi ex
    have len : u.length+1 = s.length+1+1+bs.length := by simp [u];omega
    have sub : putLayer (u.length+1) p (peel (u.length+1) p (segment p ts)) = segment p ts ∧
        ((peel (u.length+1) p (segment p ts)).val = .empty ∨
          (peel (u.length+1) p (segment p ts)).val ∈ scan (u.length+1) ts) := by
      have l := congrArg List.length eq
      rw [List.length_append] at l
      generalize tt : ts = ms at zz exit l ⊢
      cases ms with
      | nil => rw [show segment p [] = [] from rfl,peel_nil,put_nil];exact ⟨rfl,.inl rfl⟩
      | cons a ms =>
        rw [segment,List.takeWhile_cons];split
        · next y =>
          have q : first a = some p := by
            cases a with
            | nil => contradiction
            | cons e es =>
              have lo : p ≤ e.1 := of_decide_eq_true y
              have hi := exit e.1 rfl
              rw [first,show e.1 = p by omega]
          have tr : trigger true a = some p := trigger_iff.mpr ((kid_next h zz q).imp_right (fun u => ⟨rfl,u⟩))
          exact ih ms (by change ms.length < cs.length;rw [List.length_cons] at l;omega)
            (Context.tail (ds:=pair p::bs) zz) tr
        rw [peel_nil,put_nil];exact ⟨rfl,.inl rfl⟩
    dsimp only
    rw [k,peel_cons,if_pos rfl]
    dsimp only
    rw [firstCut,rest,← len,put_cons,unkid_width,back,
      show s.length+1+(bs.length+1) = u.length+1 by omega]
    have eta (w : Layer) : Layer.mk w.kids w.val = w := by cases w;rfl
    rw [eta,sub.1]
    refine ⟨rfl,sub.2.imp_right ?_⟩
    intro m
    rw [len] at m
    rw [unfold_scan,R5ZBTZone.step,show port (pair p) = none from rfl]
    apply List.mem_append_right
    rw [← eq,len];exact scan_past hi exit m
end R5ZZoneBTRun
