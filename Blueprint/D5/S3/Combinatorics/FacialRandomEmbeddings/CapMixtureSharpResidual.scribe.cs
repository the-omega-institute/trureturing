using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class CapMixtureSharpResidualDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp third moment and exact capped-sector margins",
        H("Sharp third moment and exact capped-sector margins"), Blocks(
            Describe.Lean(DescribeId.Create("cap-cubic-separator"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.separator"),
                H("The cubic separator is nonnegative for all nonnegative weighted moments"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite index type and nonnegative weights and states, the exact expression M3 − 2l M2 + l² M1 equals the sum of the nonnegative terms w x (x−l)². This is a universal finite moment inequality, not restricted to block-OR states."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cap-third-moment-lower-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.third_lower_bound"),
                H("The first and second moments force a sharp lower bound on the third"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative weights and states and positive first moment, choosing l=M2/M1 gives M2²/M1 ≤ M3. No normalization or upper bound on the states is required for this lower inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cap-sharp-two-point"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.two_point_attains"),
                H("Two atoms attain the sharp third moment at compatible first two moments"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive first moment a and a² ≤ b ≤ a, the explicit two-atom law on zero and b/a has third moment b²/a. The source uses the retained CapMixtureSeparation moment definition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cap-single-site-margin"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.original_cap_margin_exact"),
                H("The single-site event margin has an exact rational form"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For m ≥ 3, the normalized one- and two-cap event weights give exactly 729 divided by 64m(m−1)(m+2)(8m+1). This is the literal finite-sector arithmetic margin, not the stronger block margin."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cap-zero-coin-margin"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.zero_coin_error"),
                H("The mass outside the all-zero cap string has an exact rational form"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal mass outside the zero string equals 207 divided by 64(m+2). It gives the matching upper order for the stipulated capped-sector law; no full physical sampler attachment or Borel-mixture proof is asserted."))), DescribeRole.Theorem))));
}
