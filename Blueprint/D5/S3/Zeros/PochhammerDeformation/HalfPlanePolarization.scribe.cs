using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.PochhammerDeformation;

internal sealed class HalfPlanePolarizationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Right Half-plane Polarization",
        H("Right Half-plane Polarization"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("halfplanepolarization-diagonal"),
                DeclarationHandle.Create(Prefix + "diagonal"),
                H("Diagonal polynomial"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The kth coefficient of the diagonal sum is c_k times choose(n,k), for k from zero to n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("halfplanepolarization-coeff-diagonal"),
                DeclarationHandle.Create(Prefix + "coeff_diagonal"),
                H("Coefficient readout"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Taking the kth coefficient yields c_k times choose(n,k), including k>n where the binomial coefficient vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("halfplanepolarization-sum-mul-esymm-ne-zero-of-nonpos-real-roots"),
                DeclarationHandle.Create(Prefix + "sum_mul_esymm_ne_zero_of_nonpos_real_roots"),
                H("Two-family nonvanishing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If both multisets have entries of positive real part and every zero of the collapsed diagonal polynomial is real nonpositive, the weighted sum of products of equally indexed elementary symmetric functions does not vanish. The proof polarizes each multiset independently and uses the exclusion of the nonpositive real axis by the product of two numbers of positive real part."))),
                DescribeRole.Theorem))));
}
