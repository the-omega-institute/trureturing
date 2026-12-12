using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Spikes;

internal sealed class MoralesCharacteristicDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The dependent transversals force characteristic two by a rank-one determinant relation.",
        H("The characteristic obstruction from normalized transversals"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-transversal-independence"),
                DeclarationHandle.Create(Module + ".linearIndependent_rankOne_iff"),
                H("A rank-one perturbation of an independent family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Given a finite independent family, use a linear combination of its vectors as a common "
                            + "direction and add a multiple of that direction to each vector. The new family is independent "
                            + "exactly when one plus the sum of the products of the two sets of coefficients is nonzero. "
                            + "In the span of the original family, the updated coordinate matrix is the identity plus an "
                            + "outer product. Mathlib’s matrix determinant lemma computes its determinant."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-transversal-characteristic"),
                DeclarationHandle.Create(Module + ".ringChar_eq_two_of_allB_switches"),
                H("Four dependencies constrain the characteristic"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Index the six independent second endpoints by three pairs. Each replacement of a single pair by "
                            + "first endpoints is dependent, and the transversal of all first endpoints is dependent. The "
                            + "rank-one perturbation criterion converts these dependencies into equations on the three pair "
                            + "sums. Their combination gives two equal to zero in the field."))),
                DescribeRole.Theorem))));
}
