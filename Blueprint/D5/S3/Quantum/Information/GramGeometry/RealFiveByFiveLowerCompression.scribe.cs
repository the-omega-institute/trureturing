using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveLowerCompressionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLowerCompression";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coupled trace caps force a determinant gap for a shifted two-slice Frobenius Gram matrix.",
        H("Lower Frobenius compression and a trace gap"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("det-lt-neg-sq-of-coupled-caps"),
                DeclarationHandle.Create(Owner + ".det_lt_neg_sq_of_coupled_caps"),
                H("Determinant gap from coupled trace caps"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let a, b, TJ, D, M, B, X, U, gap and C be real. Assume D ≥ 0, B > 0, " +
                        "X ≥ 0, ab ≥ 0, ab + BD ≤ M, TJ² ≤ DX, U ≥ 0, M(B+X) ≤ BU², gap > 0, " +
                        "and |C−TJ| > U+gap. The symmetric two-by-two matrix with diagonal (a,b) " +
                        "and off-diagonal C has determinant strictly less than −gap².")),
                    Paragraph(Text(
                        "The shared deficit D bounds the sum √(ab) + |TJ| by U. The triangle " +
                        "inequality then gives |C| > √(ab) + gap and hence ab−C² < −gap²."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For the conditional row 901 application, take a single real matrix G with a finite " +
                "row set κ and column set Fin 5 × Fin 5. In a finite orthonormal eigenfamily v of GGᵀ " +
                "with eigenvalues l, require l(j) ≥ 3+h+c₀ for each j. Take an orthonormal pair w(0), " +
                "w(1) in its span with explicit real coefficients. Form P and W by applying the same " +
                "gramSlice G to those directions in the same coordinates. Its two-slice Frobenius " +
                "Gram matrix minus (3+h+c₀)I is positive semidefinite by the Rayleigh inequality. " +
                "The zero linear combination also satisfies that quadratic-form inequality.")),
            Paragraph(Text(
                "On these same witnesses require ‖P‖²_F = 3+k−D, ‖W‖²_F = 7+h+x₀−(3+k−D), " +
                "and T_E+T_J = C = tr(PᵀW). Put Q = k−h−c₀ and A = 1−k−c₀+x₀. Require " +
                "0 ≤ D ≤ Q ≤ 94101/1000000, 0 ≤ A+D, A ≤ 427443/500000, " +
                "T_J² ≤ D·99/1000, and |T_E| > 773/2500. For the shifted diagonal " +
                "(Q−D,A+D) the determinant is strictly below −81/1562500, contrary to " +
                "positive semidefiniteness.")),
            Paragraph(Text(
                "The closed row has R116 index 901, the empty R117 address and R115 parent 240 " +
                "in R115_open_original_probe_1. Its intervals in (s,t,r) are [93/2048,1489/32768], " +
                "[319/2048,2553/16384], and [6123/32768,1531/8192]. The inherited collision frame " +
                "uses h = 3/1000+3s² and c₀ = 43/2000. The trace split uses J = {1,2}, E = {3,4,5}, " +
                "and T_I = tr(P_I H_II) for I = E,J, where H is the symmetric part of W and P " +
                "is diagonal in the common frame. Moving from the ambient real product-capped PSD Gram " +
                "and its inclusive leading-five sum ≥ 19003/1000 to the same-frame eigenspan pair, " +
                "eigenvalue floor, energy and trace identifications, and the scalar bounds on those " +
                "witnesses remains open.")))));
}
