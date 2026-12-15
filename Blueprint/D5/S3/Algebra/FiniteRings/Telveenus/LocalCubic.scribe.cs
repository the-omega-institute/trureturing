using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings.Telveenus;

internal sealed class LocalCubicDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over a finite local ring with nonzero nilpotent maximal ideal, an injective cubic induces a residue-field permutation and has unit derivative everywhere.",
        H("Necessary conditions for cubic permutation over a finite local ring"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("residue-bijective-and-derivative-is-unit"),
                DeclarationHandle.Create("D5/S3/Algebra/FiniteRings/Telveenus/LocalCubic.residue_bijective_and_derivative_isUnit"),
                H("Residue bijectivity and unit derivatives"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let R be a finite commutative local ring with nonzero nilpotent maximal ideal. "
                    + "If Ax³ + Bx² + Cx is injective on R, its reduction permutes the residue field "
                    + "and 3Ax² + 2Bx + C is a unit for every x in R."))),
                DescribeRole.Theorem))));
}
