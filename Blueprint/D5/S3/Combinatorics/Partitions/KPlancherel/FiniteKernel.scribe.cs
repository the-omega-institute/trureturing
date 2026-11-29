using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class FiniteKernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A strictly positive harmonic function gives a probability transition by diagonal scaling. Reversal through an involution supplies the stationary product. A maximizer of the ratio of any stationary vector to that product forces the same ratio along every positive edge.", H("FiniteKernel"), Blocks(
            Paragraph(Text("A strictly positive harmonic function gives a probability transition by diagonal scaling. Reversal through an involution supplies the stationary product. A maximizer of the ratio of any stationary vector to that product forces the same ratio along every positive edge.")),
            Describe.Lean(DescribeId.Create("finitekernel-stationary"),
                DeclarationHandle.Create(Module + ".Stationary"), H("Stationary"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def Stationary (P : S → S → F) (u : S → F) : Prop"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("finitekernel-stationaryprobability"),
                DeclarationHandle.Create(Module + ".StationaryProbability"), H("StationaryProbability"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def StationaryProbability (P : S → S → F) (u : S → F) : Prop"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("finitekernel-doob"),
                DeclarationHandle.Create(Module + ".doob"), H("doob"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def doob (Q : S → S → F) (h : S → F) (x y : S) : F"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("finitekernel-doob-row-sum"),
                DeclarationHandle.Create(Module + ".doob_row_sum"), H("doob_row_sum"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem doob_row_sum (Q : S → S → F) (h : S → F) (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x) (x : S) : (∑ y, doob Q h x y) = 1"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitekernel-stationary-product"),
                DeclarationHandle.Create(Module + ".stationary_product"), H("stationary_product"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem stationary_product (Q : S → S → F) (h : S → F) (c : S ≃ S) (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x) (reverse : ∀ x y, Q x y = Q (c y) (c x)) : Stationary (doob Q h) (fun x => h x * h (c x))"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitekernel-unique-normalized-product"),
                DeclarationHandle.Create(Module + ".unique_normalized_product"), H("unique_normalized_product"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem unique_normalized_product [Nonempty S] (Q : S → S → F) (h : S → F) (c : S ≃ S) (involutive : Function.Involutive c) (nonnegative : ∀ x y, 0 ≤ Q x y) (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x) (reverse : ∀ x y, Q x y = Q (c y) (c x)) (connected : ∀ x y, Relation.ReflTransGen (fun a b => 0 < doob Q h a b) x y) : let w := fun x => h x * h (c x) let Z := ∑ x, w x let π := fun x => w x / Z StationaryProbability (doob Q h) π ∧ (∀ u, StationaryProbability (doob Q h) u → u = π) ∧ (∀ x, π (c x) = π x)"))), DescribeRole.Theorem)), []));
}
