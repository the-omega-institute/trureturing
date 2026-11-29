using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class CoverColumnsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite sum over the legal raw columns realizes the one-step ratio in the paper. The abacus characterizes each positive-width column by the first occupied position after the boundary vacancy.", H("CoverColumns"), Blocks(
            Paragraph(Text("A finite sum over the legal raw columns realizes the one-step ratio in the paper. The abacus characterizes each positive-width column by the first occupied position after the boundary vacancy.")),
            Describe.Lean(DescribeId.Create("covercolumns-projectedcolumns"),
                DeclarationHandle.Create(Module + ".projectedColumns"), H("projectedColumns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def projectedColumns (m μ : Reduced k) : Finset (Fin k)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("covercolumns-residueword-formperm-apply"),
                DeclarationHandle.Create(Module + ".residueWord_formPerm_apply"), H("residueWord_formPerm_apply"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem residueWord_formPerm_apply (e : Equiv.Perm (Fin (k + 1))) (l : Fin (k + 1)) : (residueWord e).formPerm l = e.symm (runner k ((e l).val + 1))"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-residueword-exchange"),
                DeclarationHandle.Create(Module + ".residueWord_exchange"), H("residueWord_exchange"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem residueWord_exchange (e : Equiv.Perm (Fin (k + 1))) (a b : Fin (k + 1)) : (residueWord (e.trans (Equiv.swap (e a) (e b)))).formPerm = exchange (residueWord e).formPerm a b"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-residueword-predecessor"),
                DeclarationHandle.Create(Module + ".residueWord_predecessor"), H("residueWord_predecessor"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem residueWord_predecessor (e : Equiv.Perm (Fin (k + 1))) {a b : Fin (k + 1)} (h : e b = runner k (((e a).val : ℤ) - 1)) : (residueWord e).formPerm b = a"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-rows-injective"),
                DeclarationHandle.Create(Module + ".rows_injective"), H("rows_injective"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem rows_injective : Function.Injective (@rows k)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-rawcolumntarget-injective"),
                DeclarationHandle.Create(Module + ".rawColumnTarget_injective"), H("rawColumnTarget_injective"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem rawColumnTarget_injective (m : Multiplicities k) : Function.Injective (rawColumnTarget m)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-weakcovercolumns-iff-first-occupied-row"),
                DeclarationHandle.Create(Module + ".weakCoverColumns_iff_first_occupied_row"), H("weakCoverColumns_iff_first_occupied_row"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem weakCoverColumns_iff_first_occupied_row (hk : 0 < k) {m : Multiplicities k} (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows m) (i : Fin k) : i ∈ weakCoverColumns m ↔ ∃ j : ℕ, shortHookCount κ k j = i.val ∧ Occupied κ (abacusHole κ j + 1) ∧ ¬ Occupied κ (abacusHole κ (j + k + 1 - shortHookCount κ k j) + 1)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-occupied-after-hole-of-ge-height"),
                DeclarationHandle.Create(Module + ".occupied_after_hole_of_ge_height"), H("occupied_after_hole_of_ge_height"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem occupied_after_hole_of_ge_height (κ : YoungDiagram) {j : ℕ} (hj : κ.colLen 0 ≤ j) : Occupied κ (abacusHole κ j + 1) ↔ j = κ.colLen 0"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-abacushole-prev-of-not-occupied"),
                DeclarationHandle.Create(Module + ".abacusHole_prev_of_not_occupied"), H("abacusHole_prev_of_not_occupied"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem abacusHole_prev_of_not_occupied (κ : YoungDiagram) {j : ℕ} (h : ¬ Occupied κ (abacusHole κ j + 1)) : 0 < j ∧ abacusHole κ (j - 1) = abacusHole κ j + 1"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-shorthookcount-prev-eq-iff"),
                DeclarationHandle.Create(Module + ".shortHookCount_prev_eq_iff"), H("shortHookCount_prev_eq_iff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem shortHookCount_prev_eq_iff (κ : YoungDiagram) (core : IsCore k κ) {j : ℕ} (hj : 0 < j) (hnext : ¬ Occupied κ (abacusHole κ (j + k + 1 - shortHookCount κ k j) + 1)) : shortHookCount κ k (j - 1) = shortHookCount κ k j ↔ ¬ Occupied κ (abacusHole κ j + 1)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-bottom-mem-weakcovercolumns"),
                DeclarationHandle.Create(Module + ".bottom_mem_weakCoverColumns"), H("bottom_mem_weakCoverColumns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem bottom_mem_weakCoverColumns (hk : 0 < k) {m : Multiplicities k} (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows m) : (⟨0, hk⟩ : Fin k) ∈ weakCoverColumns m"))), DescribeRole.Theorem)), []));
}
