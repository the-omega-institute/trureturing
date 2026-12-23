using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations;

internal sealed class ProbeSeparationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp lower bound for impossible ordered-cell relabelings",
        H("Sharp lower bound for impossible ordered-cell relabelings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("physical-balanced-probe-placement"),
                DeclarationHandle.Create(Owner + ".pair_placement"),
                H("The four images of a balanced probe"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose distinct labels i and j. The balanced-pair probe has probability one quarter at the images of the two diagonal cells and the two directions of the edge joining i and j. It has zero mass at every other cell for any cell permutation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-invalid-relabelling-probe"),
                DeclarationHandle.Create(Owner + ".invalid_has_failing_probe"),
                H("A single probe separates each invalid permutation from every density output"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If a permutation of ordered cells cannot be realized for every input density, some basis or balanced-pair probe has a permuted target at total variation distance at least one minus the square root of three divided by two from every output density.")),
                    Paragraph(Text("A misplaced basis cell, a split edge or an edge disjoint from the two diagonal labels each gives a bound of at least one quarter. If the displaced edge shares one diagonal endpoint, the event bounds and its positive two-by-two minor give the sharp constant."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-uniform-square-probe"),
                DeclarationHandle.Create(Owner + ".probe_density"),
                H("The uniform square-support law is a physical probe"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a nonempty set of labels, the normalized rank-one superposition has squared-modulus readout uniform on the ordered pairs of those labels and zero on all other ordered cells."))),
                DescribeRole.Theorem))));
}
