import R5ZZoneYRunPrefix
import R5ZYRestore
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
variable {p : Bool} {m n x : ℕ} {pre w u v t r : Word} {ds ys : Blocks}
variable {f g : Word → Option Word}

theorem aligned (a : R5ZYZone.Internal w) (k : Increasing Y.score Y.score (Used w f))
    (h : rename f w = some t) : (supportLeaves w).mapM f = some (supportLeaves t) := by
  obtain ⟨_,n,_,_,e,_⟩ := renamed a k h
  have v := word_ready.valid (native_names a)
  have q := word_ready.valid n
  obtain ⟨ys,j⟩ := Table.map_all.mpr (rename_defined.mp ⟨_,h⟩)
  have b := Table.map_iff.mp j
  have ord : ys.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i l u r z
    have ui : i < (supportLeaves w).length := b.length_eq.symm ▸ u
    have rl : l < (supportLeaves w).length := b.length_eq.symm ▸ r
    have p : Used w f (supportLeaves w)[i] ys[i] :=
      ⟨List.getElem_mem ui,(List.forall₂_iff_get.mp b).2 i ui u⟩
    have s : Used w f (supportLeaves w)[l] ys[l] :=
      ⟨List.getElem_mem rl,(List.forall₂_iff_get.mp b).2 l rl r⟩
    have d := (v.rank _ p.1 _ s.1).mp (List.pairwise_iff_getElem.mp v.order i l ui rl z)
    exact (q.rank _ ((e _).mpr ⟨_,p⟩) _ ((e _).mpr ⟨_,s⟩)).mpr ((k.lt p s).mp d)
  have same : ys = supportLeaves t := by
    apply ord.eq_of_mem_iff q.order
    intro y;rw [show words.directory (names t) = supportLeaves t from rfl,e]
    constructor
    · exact fun m => Table.memberRight b m
    rintro ⟨x,l,s⟩
    obtain ⟨u,m,d⟩ := Table.memberLeft b l
    rwa [Option.some.inj (s.symm.trans d)]
  rw [j,same]

theorem inverse (a : R5ZYZone.Internal w) (k : Increasing Y.score Y.score (Used w f))
    (h : rename f w = some t) (r : ∀ x y, Used w f x y → g y = some x) : rename g t = some w := by
  obtain ⟨e,_,_,_,_,z⟩ := renamed a k h
  apply Option.map_eq_some_iff.mpr
  refine ⟨names w,Table.reverse_map e ?_,z⟩
  intro x m y b
  have q := (renamed_one a k m b).2.2.reverse.sub (fun y x p => r x y p)
  obtain ⟨s,rfl⟩ := native_names a x m
  exact words_ok.apply_rename q

def renameMap (table : List (Word × Word)) (h : Word) : Option Word :=
  if table.isEmpty then some h else rename (fun x => table.lookup x) h

theorem map_defined {table : List (Word × Word)} (a : table ≠ []) :
    (∃ t, renameMap table w = some t) ↔ ∀ x ∈ supportLeaves w, ∃ y, table.lookup x = some y := by
  rw [renameMap,if_neg (by simpa using a),rename_defined]

theorem checked_head (h : YRestore.read? ds = some u) (b : w ∈ ds) :
    RealHead (treeHead w) ∧ Native Y (names (treeHead w)) ∧
    Native Y (values (extractZones (treeHead w) true)) ∧
    install (extractZones (fullHead (treeHead w))) = fullHead (treeHead w) ∧
    install (extractZones (treeHead w) true) true = treeHead w := by
  obtain ⟨s,_,e,a⟩ := YRestore.read_iff.mp h
  obtain ⟨r,n,k,z⟩ := from_entry e a b
  exact ⟨r,n,native r.1 true,k,z⟩

open scoped Ordinal
open Ordinal (omega0)

theorem used_column (e : (supportLeaves w).mapM f = some ys) (h : Used w f u v) :
    ∃ j : ℕ, (supportLeaves w)[j]? = some u ∧ ys[j]? = some v := by
  have c := List.getElem?_idxOf h.1
  obtain ⟨_,b,k⟩ := Table.column (Table.map_iff.mp e) c
  exact ⟨_,c,b.trans (k.symm.trans h.2)⟩

theorem checked_increasing (a : R5ZYZone.Internal w) (e : (supportLeaves w).mapM f = some ys)
    (s : ys.Pairwise (· < ·)) (c : ys.all YRestore.epsilon = true) :
    Increasing Y.score Y.score (Used w f) := by
  have d (x y) (h : Used w f x y) : ω ^ Y.score y = Y.score y := by
    obtain ⟨_,_,b⟩ := used_column e h
    obtain ⟨u,rfl,k⟩ := YRestore.epsilon_iff.mp (List.all_eq_true.mp c _ (List.mem_of_getElem? b))
    have r : Y.score u.val = OmegaY.Normalization.rank u :=
      (Y.read ⟨u,k.1⟩).trans (OmegaY.Normalization.generated_rank ⟨u,k.1⟩).symm
    rw [r];exact k.2
  refine ⟨fun h _ => d _ _ h,?_⟩
  intro x y u v h k
  obtain ⟨_,i,j⟩ := used_column e h
  obtain ⟨_,l,r⟩ := used_column e k
  have z := word_ready.valid (native_names a)
  have q := ylt u v (d _ _ h) (d _ _ k)
  rw [Ylt,decide_eq_true_eq] at q
  exact (z.rank x h.1 y k.1).symm.trans (((Table.lookup_lt z.order i l).symm.trans
    (Table.lookup_lt s j r)).trans q)

def lookup (fromList toList : Blocks) (x : Word) := (Table.number fromList x).bind fun j => toList[j]?

theorem checked_table (a : RealHead w) (e : (supportLeaves w).mapM f = some ys)
    (s : ys.Pairwise (· < ·)) (c : ys.all YRestore.epsilon = true) :
    ∃ t, rename f w = some t ∧ HeadShape t ∧ body (atHead false t) = body (atHead false w) ∧
      (names w).mapM (words.rename f) = some (names t) ∧ Native Y (names t) ∧
      supportLeaves t = ys ∧ rename (lookup ys (supportLeaves w)) t = some w := by
  have k := checked_increasing a.1 e s c
  obtain ⟨t,h⟩ := rename_defined.mpr (Table.map_all.mp ⟨_,e⟩)
  obtain ⟨b,n,_,d,_⟩ := renamed a.1 k h
  refine ⟨t,h,head_rename a k h,d,b,n,Option.some.inj ((aligned a.1 k h).symm.trans e),
    inverse a.1 k h ?_⟩
  intro x y g
  obtain ⟨j,u,v⟩ := used_column e g
  rw [lookup,(Table.lookup s).mpr v,Option.bind_some,u]

end R5ZZoneYRun
