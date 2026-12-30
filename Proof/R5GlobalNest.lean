import R5GlobalTotal
import R5SeriesFigureInfinite

/-! 单出口代换保持右端的最低活动列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global.Nested
open R5Series R5Series.Figure R5Series.Figure.Nest
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.Normalization.Scale.Table (lt lower take_bit)
open R5PointAnchor (code bare child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
variable {y u v : GeneratedExpr} {x z t d : Cut} {j K : ℕ} {p q : Data}

theorem upper {a b : Ordinal.{0}} (lt : a < b) (fix : ω ^ b = b) : a * ω ≤ b := by
  rcases (bot_le : 0 ≤ a).eq_or_lt with eq|pos
  · change 0 = a at eq;rw [← eq,zero_mul];exact bot_le
  have c : IsPrincipal (· + ·) b := fix ▸ isPrincipal_add_omega0_opow _
  rw [← Ordinal.iSup_natCast,(isNormal_mul_right pos).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  apply le_of_lt
  induction n with
  | zero => rw [Nat.cast_zero,mul_zero];exact pos.trans lt
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one];exact c ih lt

theorem more (b : Host K j y x) (l : R z < R x) (r : RoomB z d)
    (m : code t = Socket.out ((code x).columns.take j) (j-1) (code z)) :
    ∃ a, code a = (code t).snoc (bare (j+1)) := by
  obtain ⟨n,h⟩ := R5PointAnchor.cofinal l
  have live : R5PointAnchor.Live (code x) := by
    have e : code x = (TBMS.Native.Expr.ofColumns ((code x).columns.take j)).snoc (Grid.dbl (j-1) 0) := by
      apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
      rw [TBMS.Native.Expr.columns,TBMSY.Band.list_columns];exact b.col
    exact ⟨_,_,_,_,e⟩
  have h' : R d ≤ R (child x (n+1)) := by
    rw [r.rank];exact upper (h.trans_lt (R5PointAnchor.increasing live (Nat.lt_succ_self n)))
      (b.fixed _).fixed
  obtain ⟨a,_,e⟩ := Rows.shrink (by rw [b.count];have := b.wide;omega) (b.next_code (n+1)) h'
  rw [r.extra,Socket.out_snoc,b.count,← m] at e
  refine ⟨a,?_⟩
  rw [e];simp [Socket.port,bare,Exit.column,Exit.cells,Exit.word,Nat.add_comm]

theorem walk (b : Host K j y x) (l : R z < R x) (r : RoomB z d)
    (g : R5PointAnchor.Ready (code z).columns)
    (m : code t = Socket.out ((code x).columns.take j) (j-1) (code z)) :
    ∃ a, code a = (code t).snoc (bare 1) := by
  have w := b.wide
  obtain ⟨a,e⟩ := more b l r m
  have ct : (code t).columns = (code x).columns.take j ++ (bare (j-1+1) ::
      (code z).columns.tail.map (TBMSY.BTBMS.NER.Raw.raiseColumn 1 j)) := by
    rw [m,Socket.out_cols,Socket.run,Socket.full g,b.count]
  have i : (code t).columns[j]? = some (bare (j-1+1)) := by
    rw [ct,List.getElem?_append_right b.count.le,b.count,Nat.sub_self];rfl
  have h : R4Prefix.Path ((code t).snoc (bare (j-1+1))) (code a) := by
    have v := R5PointAnchor.gen a
    rw [e] at v ⊢
    exact R5PointAnchor.carry (Nat.succ_pos j) i v (by simp [bare,TBMS.Native.Column.entries])
  have c : ∀ i, 2 ≤ i → i < j → Chain (code t).columns i := by
    intro i v l0
    induction i using Nat.strongRecOn with
    | ind i ih =>
      obtain ⟨r,m,p,q,_,f⟩ := b.shape.atCol v (by rw [b.len];omega)
      have e0 : (code t).columns[i]? = some (Grid.dbl r m) := by
        rw [ct,List.getElem?_append_left (by rw [b.count];exact l0),List.getElem?_take_of_lt l0,f]
      have k := lt p.low
      apply Chain.more e0
      rcases q with rfl|u
      · exact .zero
      exact ih _ (by omega) u (by omega)
  obtain ⟨t',q,_⟩ := R5PointAnchor.of_path ((c (j-1) (by omega) (by omega)).path h)
  exact ⟨_,q⟩

theorem weak (l : Level K (board y) x) : ∃ v, WeakRoom y v := by
  have w := l.wide
  apply support y (by omega)
  intro i a c
  rcases lt_or_ge i 2 with s|s
  · obtain rfl : i=1 := by omega
    have d := (base_peak (K+2)).bit
    rw [← l.base] at d
    exact (take_bit.mp (lower d (OmegaY.Normalization.Scale.Loc.head _ _ _) (minG d))).2
  exact (l.attached le_rfl (by decide) s c).mpr ⟨rfl,rfl⟩

theorem compatible (h : Head (raw y x)) : Room y x := by
  obtain ⟨a,b,e,u⟩ := h
  have s : y = a := Subtype.ext (Subtype.ext (congrArg Prod.fst e))
  have z : x = b := Subtype.ext (Subtype.ext (congrArg Prod.snd e))
  rw [s,z];exact u

theorem head (h : Inside K p) : Head p := by
  induction h with
  | start a => exact figure_head a
  | @attach j p q b f a l ih =>
    obtain ⟨y,x,rfl,s⟩ := host b f
    obtain ⟨v,z,rfl,o⟩ := a.matched
    obtain ⟨d,r⟩ := (compatible ih).ordinary
    have k := (rank_lt x z).mpr l
    obtain ⟨u,t,c,m,_⟩ := s.place o k
    have h' := s.result o c m
    obtain ⟨t',e⟩ := walk s k r o.fixed.ready m
    obtain ⟨_,cs,g,_⟩ := h'.fixed.ready
    exact ⟨u,t,Prod.ext (s.mount o c) (R4Validity.enc_injective ((mount_code s o.fixed.ready).trans m.symm)),
      h'.rank,weak h',⟨t',⟨_,g⟩,e⟩⟩

def nested : Support where
  toTranslation := R5Translator.nested
  room := by
    intro s x e
    obtain ⟨_,h⟩ := (Nest.graph _ _).mp e
    exact head h

def heads := seeds.combine nested

def base := R5Global.base.merge (R5Translator.nested.merge heads.limit)

def sums := heads.sum base

abbrev Domain := heads.Domain base

theorem heads_iff : heads.Pair p ↔ (∃ K, p = stamp K) ∨ ∃ K, Inside K p := by
  unfold Support.Pair heads Support.combine
  rw [R5Translator.Translation.merge_iff]
  exact or_congr (seed_graph _ _) (Nest.graph _ _)

theorem mark (h : Inside K p) : heads.Pair p := heads_iff.mpr (.inr ⟨K,h⟩)

theorem add (h : Inside K p) (a : Domain q) (l : q.1 < p.1 ++ [2]) : Domain (join p q) :=
  .add (mark h) a l

theorem limit (h : Inside K p) : Domain (cap p) := by
  apply Support.Domain.final
  rw [base,R5Translator.Translation.merge_iff,R5Translator.Translation.merge_iff]
  exact .inr (.inr ((endY_iff _ _ _ _ _).mpr ⟨p,rfl,mark h⟩))

theorem inside (h : Inside K p) : Domain p := by
  apply Support.Domain.final
  rw [base,R5Translator.Translation.merge_iff,R5Translator.Translation.merge_iff]
  exact .inr (.inl (Nest.pair h).1)

theorem extend (h : R5Global.Domain p) : Domain p := by
  induction h with
  | final e =>
    apply Support.Domain.final
    rw [base,R5Translator.Translation.merge_iff];exact .inl e
  | up _ ih => exact .up ih
  | add e _ l ih =>
    apply Support.Domain.add _ ih l
    exact heads_iff.mpr (((R5Global.heads_iff _).mp e).imp_right
      (fun ⟨k,u⟩ => ⟨k,Inside.start u⟩))

theorem graph (s : List ℕ) (x : BTBMS.Forest) : sums.toOrdinary s = some x ↔ Domain (s,x) :=
  heads.graph base s x

theorem pair (h : Domain p) : sums.toOrdinary p.1 = some p.2 ∧ sums.toWeak p.2 = some p.1 ∧
    R5Translator.EqualRank p.1 p.2 := heads.pair base h

theorem inverse (s : List ℕ) (x : BTBMS.Forest) : sums.toOrdinary s = some x ↔ sums.toWeak x = some s :=
  sums.inverse _ _

end R5Global.Nested
