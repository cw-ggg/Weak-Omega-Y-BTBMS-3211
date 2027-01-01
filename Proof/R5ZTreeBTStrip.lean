import R5ZTreeBTSite
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

variable {E F : Forest} {x y : Cut} {o z : ColAddr} {q i j : ℕ} {π : List (ℕ × ℕ)} {ts : List Column}

abbrev advance (z : ColAddr) (k : ℕ) := atCol z.path (z.col+k)

theorem num_adv (z : ColAddr) (k : ℕ) : (advance z k).num 0 = z.num 0+k := by
  simp [ColAddr.num,Nat.add_assoc]

theorem adv_tail (e : (localSuffix E z).cols = bs ++ cs) :
    (localSuffix E (advance z bs.length)).cols = cs := by
  change (((E.forestAt z.path).getD .empty).cols.drop (z.col+bs.length)) = cs
  rw [← List.drop_drop];change (localSuffix E z).cols.drop _ = _;rw [e,List.drop_left]

theorem here (e : (localSuffix E z).cols = c::cs) : E.colAt z = some c ∧ follow E z = cs := by
  have t : ((E.forestAt z.path).getD .empty).cols[z.col]? = some c := by
    rw [← List.head?_drop];change (localSuffix E z).cols.head? = _;rw [e];rfl
  refine ⟨?_,adv_tail (bs:=[c]) e⟩
  rw [Tree.colAt];cases g : E.forestAt z.path <;> rw [g] at t
  · simp [Tree.empty,Tree.cols] at t
  exact t

def Ends (x : Cut) (o : ColAddr) (p : ℕ) (v : Forest) := v = Tree.empty ∨ ∃ z,
  o.path = z.path ∧ x.val.val.colAt z = some (bare p) ∧ v = value (z.num 0) p (follow x.val.val z)

def Locs (x : Cut) (z : ColAddr) (p : ℕ) (w : Layer) :=
  Base w.val ∧ Ends x z p w.val ∧ Desc w.kids ∧ (∀ e ∈ w.kids, ∃ o, Site x o p e ∧ z.path = o.path) ∧
  ∀ e es, w.kids = e::es → Site x z p e

theorem no_more (u : Exit p ts) (hi : ∀ a ∈ cs, stays p a = true)
    (eq : (localSuffix x.val.val z).cols = bare p :: (cs ++ ts)) :
    let w := peel (z.num 0) p (bare p::cs)
    putLayer (z.num 0) p w = bare p::cs ∧ Locs x z p w := by
  obtain ⟨a,b⟩ := here eq
  have y := detached x.val.property a
  have e : segment p (follow x.val.val z) = cs := by rw [b];exact (split_segment hi u).1
  let v := value (z.num 0) p (follow x.val.val z)
  have pe : peel (z.num 0) p (bare p::cs) = plain v := by
    rw [peel_cons,if_neg (show bare p ≠ pair p by simp [bare,pair,lowRoot])]
    unfold v value;rw [e];rfl
  dsimp only;rw [pe]
  have k := y.2
  rw [eq,segment,List.takeWhile_cons,if_pos (show stays p (bare p) = true from decide_eq_true le_rfl),
    ← segment,(split_segment hi u).1] at k
  have b : Positive v := by unfold v;rw [value_eq];exact ⟨_,rfl⟩
  exact ⟨k.symm,.inr b,.inr ⟨z,rfl,a,rfl⟩,List.Pairwise.nil,by simp [plain],by simp [plain]⟩

theorem piece (col : x.val.val.colAt z = some (pair p)) (e : follow x.val.val z = bs ++ ts)
    (hi : ∀ a ∈ bs, stays (p+1) a = true) (ex : Exit (p+1) ts) :
    Site x z p (unkid (z.num 0) bs) ∧ rem (z.num 0) (unkid (z.num 0) bs) = .node bs := by
  let r := z.num 0
  have lt : p < r := parent_lt (std_inL x.val.property).1 (k:=0) (by rw [parents,col];rfl)
  have f : rem r (unkid r bs) = .node bs := by
    change shift 1 (r-1) (Tree.map (fun i => if r ≤ i then i+1-r else i) (.node bs)) = _
    rw [shift,treeMap_map,at_pair x.val.property col e hi]
    rintro i (rfl|l) <;> simp only [Function.comp_apply,shiftVal] <;> unfold r at * <;> split_ifs <;> omega
  have b := unkid_double (r:=r) hi
  have h : ∀ a ∈ bs, stays r a = true := by
    have k := high_shift (p:=r-1) (r:=r) (by omega) b
    change ∀ a ∈ (rem r _).cols, _ at k
    rw [f,Nat.sub_add_cancel (show 1 ≤ r by omega)] at k;exact k
  exact ⟨⟨b,col,by rw [R5Z.Phys.body,e,(split_segment h (ex.mono lt)).1];exact f.symm⟩,f⟩

theorem prepend (col : x.val.val.colAt z = some (pair p)) (e : follow x.val.val z = bs ++ ts)
    (hi : ∀ a ∈ bs, stays (p+1) a = true) (ex : Exit (p+1) ts)
    (l : Locs x (advance z (bs.length+1)) p w) :
    Locs x z p ⟨unkid (z.num 0) bs :: w.kids,w.val⟩ := by
  obtain ⟨a,f⟩ := piece col e hi ex
  refine ⟨l.1,l.2.1,List.pairwise_cons.mpr ⟨?_,l.2.2.1⟩,?_,?_⟩
  · intro d m
    obtain ⟨j,es,h⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem m)
    have b := l.2.2.2.2 _ _ h
    have sub : ∀ c ∈ bs, stays (z.num 0) c = true := by
      have := a.lt
      have k := high_shift (p:=z.num 0-1) (r:=z.num 0) (by omega) a.block
      change ∀ c ∈ (rem _ _).cols, _ at k
      rw [f,Nat.sub_add_cancel (show 1 ≤ z.num 0 by omega)] at k;exact k
    have lt : z.col < (advance z (bs.length+1)).col := Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have le := a.le b ((ColAddr.resolve_spec _ _ _ _).mpr ⟨.inr ⟨rfl,lt⟩,rfl⟩)
      (previous x.val.property ((Tree.mem_colAddrs_iff _ _).mpr (by rw [b.col];rfl)) rfl lt (by
        rw [e,show (advance z (bs.length+1)).col-(z.col+1) = bs.length by simp;omega,List.take_left];exact sub))
    have t := l.2.2.1
    rw [h] at m t
    rcases List.mem_cons.mp m with rfl|m
    · exact le
    exact ((List.pairwise_cons.mp t).1 _ m).trans le
  · intro d m;rcases List.mem_cons.mp m with rfl|m
    · exact ⟨z,a,rfl⟩
    exact l.2.2.2.1 d m
  · intro d es h;obtain rfl := (List.cons.inj h).1;exact a

theorem strip (u : Exit p ts) (hi : ∀ a ∈ cs, stays p a = true)
    (eq : (localSuffix x.val.val z).cols = cs ++ ts)
    (first : ∀ c ds, cs = c::ds → trigger true c = some p) :
    let w := peel (z.num 0) p cs
    putLayer (z.num 0) p w = cs ∧ Locs x z p w := by
  induction cs using (measure List.length).wf.induction generalizing z with
  | h cs ih =>
    cases cs with
    | nil => exact ⟨rfl,.inl rfl,.inl rfl,List.Pairwise.nil,by simp [peel_nil],by simp [peel_nil]⟩
    | cons c cs =>
      rw [List.cons_append] at eq
      rcases trigger_iff.mp (first c cs rfl) with rfl|⟨_,rfl⟩
      · exact no_more u (List.forall_mem_cons.mp hi).2 eq
      let bs := segment (p+1) cs
      let ds := cs.dropWhile (stays (p+1))
      have k : bs ++ ds = cs := List.takeWhile_append_dropWhile
      have h : ∀ a ∈ bs, stays (p+1) a = true := fun _ m => in_segment m
      have t : ∀ a ∈ ds, stays p a = true := fun _ m => hi _ (.tail _ (by rw [← k];exact List.mem_append_right _ m))
      have ex : Exit (p+1) (ds ++ ts) := by
        have v : Exit (p+1) ds := exit_drop _ _
        revert v;cases ds with
        | nil => exact fun _ => u.mono (by omega)
        | cons => exact fun v => v
      rw [← k,List.append_assoc] at eq
      obtain ⟨a,b⟩ := here eq
      have n := adv_tail (bs:=pair p::bs) (cs:=ds ++ ts) eq
      have tr : ∀ c es, ds = c::es → trigger true c = some p := by
        intro c es v
        have low := t c (by rw [v];exact .head _)
        rw [v,List.cons_append] at ex b
        have e : R5ZZoneBTRun.first c = some p := by
          cases c with
          | nil => contradiction
          | cons m ls =>
            have l : p ≤ m.1 := of_decide_eq_true low
            have y := ex m.1 rfl
            rw [R5ZZoneBTRun.first,show m.1 = p by omega]
        exact trigger_iff.mpr ((next_pair x.val.property a b e).imp_right (fun w => ⟨rfl,w⟩))
      obtain ⟨y,l⟩ := ih ds (drop_lt _ _ _) t n tr
      have f := (piece a b h ex).2
      rw [List.length_cons,num_adv,show z.num 0+(bs.length+1) = z.num 0+1+bs.length by omega] at y
      have w := prepend a b h ex l
      rw [List.length_cons,num_adv,show z.num 0+(bs.length+1) = z.num 0+1+bs.length by omega] at w
      dsimp only;rw [peel_cons,if_pos rfl];dsimp only
      let v := peel (z.num 0+1+bs.length) p ds
      refine ⟨?_,w⟩
      rw [put_cons,unkid_width,show z.num 0+(bs.length+1) = z.num 0+1+bs.length by omega]
      change pair p :: (rem _ _).cols ++ putLayer _ _ ⟨v.kids,v.val⟩ = _
      rw [f,show Layer.mk v.kids v.val = v from rfl,show putLayer _ _ v = _ from y,Tree.cols,List.cons_append,k]
end R5ZTreeBT
