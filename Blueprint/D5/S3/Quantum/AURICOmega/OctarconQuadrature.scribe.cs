using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class OctarconQuadratureDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OctarconQuadrature";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Determine the exact degree of a normalized single-mode quadrature with 64 equally weighted rational addresses.",
        H("Exact degree of a 64-address single-mode quadrature"),
        Blocks(Describe.Lean(
            DescribeId.Create("octarcon-quadrature-exact-degree"),
            DeclarationHandle.Create(Module + ".sharp_single_mode_degree"),
            H("Exactness through degree seven"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("The target centered moments are zero in odd degrees and 7 to the half-degree divided by the successor of the degree in even degrees. There are 64 equally weighted rational nodes, repetitions allowed. A table supported in the squared-radius bound seven matches all moments through degree seven. Every rational table fails at least one of the moments through degree eight.")),
                Paragraph(Text("The positive witness reflects 32 integer numerators across zero and divides them by 45. Rational arithmetic checks degrees zero through seven and the support of each node. For the obstruction, clear denominators using a least positive common denominator. An integer polynomial of degree six reads numerator parity modulo 64. Its power sum forces all numerators to have the same parity. The lower moments eliminate opposite numerator and denominator parities. When each numerator a and the common denominator d are odd, each fourth power (a² − d²)⁴ is divisible by 4096, whereas the required sum has 2-adic valuation ten.")),
                Paragraph(Text("The downstream normalized retention experiment uses R = 1/2 + x/8. Source statements, the explicit table and the modular calculation are recorded in formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1524 ."))),
            DescribeRole.Theorem))));
}
