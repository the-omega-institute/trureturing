using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class FiniteLegendrePairingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The frozen scaled Legendre kernel has an exact finite integral pairing.",
        H("Exact finite Legendre pairing"),
        Blocks(Describe.Lean(
            DescribeId.Create("scaled-legendre-exact-finite-pairing"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCompound/FiniteLegendrePairing.scaledKernel_eq_integral"),
            H("Pairing with the terminating polynomial"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "For every positive integer n and all real x and y, the frozen scaled kernel "
                    + "is the integral on the unit interval of the product of phi n evaluated at tx "
                    + "and ty. In degree m from 0 through n−1, the coefficient of phi n is "
                    + "(−1)^m divided by (m!)² times the product of 1−i²/n² over i from 1 through m.")),
                Paragraph(Text(
                    "The normalized adjacent-mode recurrence telescopes to the Christoffel–Darboux "
                    + "boundary term. Comparing the adjacent polynomial coefficients gives its "
                    + "Wronskian representation. The derivative of this Wronskian is the paired "
                    + "integrand times x−y, and the Wronskian vanishes at zero. Continuity gives "
                    + "the diagonal from the distinct-argument identity.")),
                Paragraph(Text(
                    "The finite identity supplies the kernel representation for Appendix H in both "
                    + "English and Chinese, with the spatial normalization used in Books #10463 "
                    + "and formalization request #2093.")),
                Paragraph(Text(
                    "对每个正整数 n 及任意实数 x、y，冻结的缩放勒让德核等于 phi n 在 tx 与 ty 的乘积"
                    + "对 t 在单位区间上的积分。公式涵盖对角线、零参数以及 n=1，为中英文附录 H 提供有限核表示。"))),
            DescribeRole.Theorem))));
}
