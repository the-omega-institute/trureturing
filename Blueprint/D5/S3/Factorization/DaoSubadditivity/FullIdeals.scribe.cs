using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.DaoSubadditivity;

internal sealed class FullIdealsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A property holding for a general element of the maximal ideal has a witness.",
        H("Witness for a general element"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("for-general-exists-member"),
                DeclarationHandle.Create(
                    "D5/S3/Factorization/DaoSubadditivity/FullIdeals.exists_member"),
                H("Existence of a general element"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let R be a commutative local ring with maximal ideal m and infinite " +
                    "residue field k. Let e be a k-linear equivalence from the cotangent space " +
                    "to the space of functions from Fin 2 to k, and let P be a predicate on R. " +
                    "If P holds on every lift of the cotangent points in a nonempty basic " +
                    "Zariski open in these coordinates, then some element x of m satisfies P."))),
                DescribeRole.Theorem))));
}
