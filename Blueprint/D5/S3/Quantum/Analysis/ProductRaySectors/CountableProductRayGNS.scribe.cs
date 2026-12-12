using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.ProductRaySectors;

internal sealed class CountableProductRayGNSDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/ProductRaySectors/CountableProductRayGNS.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Squared Fubini–Study angles classify the canonical qubit product-ray GNS pair.",
        H("GNS sectors of countable qubit product rays"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("product-ray-gns-dichotomy-in-projective-angles"),
                DeclarationHandle.Create(Owner + "product_ray_gns_dichotomy"),
                H("Equivalence and disjointness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Represent each ray by a unit qubit and compute the sitewise overlap moduli. " +
                        "Changing either representative by a unit phase preserves every modulus. " +
                        "The moduli define the canonical pair of product state functionals on the same qubit algebra.")),
                    Paragraph(Text(
                        "Their GNS representations are unitarily equivalent exactly when the squared local " +
                        "Fubini–Study angles are summable, and disjoint exactly when that series diverges. " +
                        "This is the canonical pair GNS dichotomy expressed through the positive-tail criterion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("product-ray-gns-equivalence-from-a-positive-tail"),
                DeclarationHandle.Create(Owner + "product_ray_gnsEquivalent_iff_exists_tailProduct_pos"),
                H("Equivalence from a positive tail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The canonical pair is GNS equivalent exactly when some overlap tail has positive limit. " +
                    "A zero overlap at one site can kill the product beginning at zero, while the tail beginning " +
                    "after that site can still have positive limit."))),
                DescribeRole.Theorem))));
}
