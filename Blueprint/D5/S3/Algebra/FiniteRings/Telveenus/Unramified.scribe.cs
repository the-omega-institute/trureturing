using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings.Telveenus;

internal sealed class UnramifiedDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With a primitive cube root of unity in the odd residue field, cubic evaluation is bijective exactly when its residue is affine with nonzero slope.",
        H("Affine residue criterion for the unramified counts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("eval-bijective-iff-affine"),
                DeclarationHandle.Create("D5/S3/Algebra/FiniteRings/Telveenus/Unramified.eval_bijective_iff_affine"),
                H("The affine residue criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let π be a surjective local ring homomorphism from a finite commutative "
                    + "ring to a field of characteristic different from two with a primitive "
                    + "cube root of unity. The evaluation of Ax³ + Bx² + Cx + D is bijective "
                    + "exactly when π(A) = π(B) = 0 and π(C) ≠ 0, for every choice of D."))),
                DescribeRole.Theorem))));
}
