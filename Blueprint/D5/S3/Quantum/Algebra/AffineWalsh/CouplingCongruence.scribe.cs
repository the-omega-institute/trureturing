using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class CouplingCongruenceDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/CouplingCongruence";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Affine inclusion constrains the possible sizes of a finite transformation supermonoid.",
        H("A cardinality constraint for coupled transformations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("card-mod-three-of-affine-supermonoid"),
                DeclarationHandle.Create(Gid + ".card_mod_three_of_affine_supermonoid"),
                H("A supermonoid containing the coordinatewise affine maps has size one modulo three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the states be coordinate arrays over a four-element field. "
                        + "The monoid contains every coordinatewise affine map on that state space, "
                        + "including the constant zero transformation and uniform scaling by a "
                        + "nonidentity field unit.")),
                    Paragraph(Text(
                        "Left composition with that scaling has cube equal to the identity. "
                        + "Its only fixed transformation sends every input to zero, since a "
                        + "nonzero coordinate cannot stay fixed under multiplication by a "
                        + "nonidentity field unit. The remaining transformations occur in "
                        + "orbits of size three.")),
                    Paragraph(Text(
                        "For the eight-cell state carrier, the uncoupled family has size "
                        + "2^96. The next full power of two, 2^97, is two modulo three, "
                        + "so it cannot be the size of a containing monoid on that carrier."))),
                DescribeRole.Theorem))));
}
