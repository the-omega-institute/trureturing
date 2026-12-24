using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class ChargedShearTraceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed nonzero scalar charge yields a positive trace floor, positive transverse exponent and a sharp reciprocal energy gap.",
        H("Charged positive-shear trace branch"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("charged-shear-trace"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/ChargedShearTrace.charged_shear_trace"),
                H("Positive quadratic branch, charge exponent and reciprocal energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take positive shear S, positive mass-square coefficient M² and coupling kappa, nonzero real scalar charge J, and nonnegative radiation input B. The limiting volume speed L is the positive square root of S²+3 kappa J²/2, and the volume speed y additionally includes B inside that square root. The trace R=M²(y−S) lies above the positive floor M²(L−S). It is the unique positive solution of R²+2 M² S R=M⁴(3 kappa J²/2+B), and rationalizing the square-root difference expresses R as M²(3 kappa J²/2+B)/(y+S).")),
                    Paragraph(Text("The exponent delta=(1−S/L)/3 equals kappa J²/(2 L(L+S)) and lies strictly between zero and one third. On the expanding homogeneous Einstein–radiation–scalar branch, B=A V^(2/3) for positive radiation constant A and volume V. The experiment derives the geometric reduction and the interpretation of delta as the transverse scale exponent. [Homogeneous scalar-charge instability](https://github.com/the-omega-institute/trureturing-experiments/pull/2941)")),
                    Paragraph(Text("For any positive trace r and positive coefficient C_s, put j=√C_s |J|. The reciprocal energy r+C_s J²/r equals 2j+(r−j)²/r. This yields the sharp lower bound 2j, with equality exactly at r=j. The canonical charged Hamiltonian has an additional nonnegative radiation contribution and a positive reference expansion factor. Its spectral analysis uses this scalar identity together with a separate coherent-operator construction. [Charged reciprocal Hamiltonian](https://github.com/the-omega-institute/trureturing-experiments/pull/2943)"))),
                DescribeRole.Theorem)
        ), []));
}
