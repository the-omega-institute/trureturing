using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class WeakCoversDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The raw weak-cover relation is a strict core inclusion with cells of a single residue. Legal columns describe the exact multiplicity updates and raise degree by one.", H("WeakCovers"), Blocks(
            Paragraph(Text("The raw weak-cover relation is a strict core inclusion with cells of a single residue. Legal columns describe the exact multiplicity updates and raise degree by one.")),
            Describe.Lean(DescribeId.Create("weakcovers-runner-of-val"),
                DeclarationHandle.Create(Module + ".runner_of_val"), H("runner_of_val"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem runner_of_val (r : Fin (k + 1)) : runner k (r.val : ℤ) = r"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weakcovers-runner-pred-iff"),
                DeclarationHandle.Create(Module + ".runner_pred_iff"), H("runner_pred_iff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem runner_pred_iff (r : Fin (k + 1)) (x : ℤ) : runner k (x - 1) = runner k ((r.val : ℤ) - 1) ↔ runner k x = r"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weakcovers-exists-sameresidue-core-packet"),
                DeclarationHandle.Create(Module + ".exists_sameResidue_core_packet"), H("exists_sameResidue_core_packet"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem exists_sameResidue_core_packet (κ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) (r : Fin (k + 1)) (hdesc : tailMin κ k core r < tailMin κ k core (runner k ((r.val : ℤ) - 1))) : ∃ τ : YoungDiagram, IsCore k τ ∧ κ < τ ∧ ∀ c ∈ τ.cells \\ κ.cells, content c % (k + 1 : ℤ) = r.val"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weakcovers-weakcover"),
                DeclarationHandle.Create(Module + ".WeakCover"), H("WeakCover"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def WeakCover (m n : Multiplicities k) : Prop"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weakcovers-rawcolumntarget"),
                DeclarationHandle.Create(Module + ".rawColumnTarget"), H("rawColumnTarget"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def rawColumnTarget (m : Multiplicities k) (i : Fin k) : Multiplicities k"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weakcovers-weakcovercolumns"),
                DeclarationHandle.Create(Module + ".weakCoverColumns"), H("weakCoverColumns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def weakCoverColumns (m : Multiplicities k) : Finset (Fin k)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weakcovers-boundedrows-eq-rows-of-counts"),
                DeclarationHandle.Create(Module + ".boundedRows_eq_rows_of_counts"), H("boundedRows_eq_rows_of_counts"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem boundedRows_eq_rows_of_counts (κ : YoungDiagram) (core : IsCore k κ) (m : Multiplicities k) (counts : ∀ l : Fin k, (boundedRows k κ).count (l.val + 1) = m l) : boundedRows k κ = rows m"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weakcovers-sameresidue-rawcolumntarget"),
                DeclarationHandle.Create(Module + ".sameResidue_rawColumnTarget"), H("sameResidue_rawColumnTarget"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sameResidue_rawColumnTarget (κ τ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ) (same : ∀ c ∈ τ.cells \\ κ.cells, content c % (k + 1 : ℤ) = residue) {m : Multiplicities k} (hm : boundedRows k κ = rows m) : ∃ i : Fin k, columnAddable m i ∧ boundedRows k τ = rows (rawColumnTarget m i) ∧ (((rankedRunner κ k core) i.castSucc).val : ℤ) = residue ∧ ∃ j : Fin (k + 1), i.castSucc < j ∧ (rankedRunner κ k core) j = runner k (((rankedRunner κ k core i.castSucc).val : ℤ) - 1) ∧ rankedRunner τ k core' = (rankedRunner κ k core).trans (Equiv.swap (rankedRunner κ k core i.castSucc) (rankedRunner κ k core j))"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weakcovers-degree-rawcolumntarget"),
                DeclarationHandle.Create(Module + ".degree_rawColumnTarget"), H("degree_rawColumnTarget"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem degree_rawColumnTarget (m : Multiplicities k) (i : Fin k) (ha : columnAddable m i) : degree (rawColumnTarget m i) = degree m + 1"))), DescribeRole.Theorem)), []));
}
