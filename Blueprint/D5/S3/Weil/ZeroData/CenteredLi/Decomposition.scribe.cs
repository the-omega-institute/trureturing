using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class DecompositionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Decomposition.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inclusive finite zero counts give the exact discrepancy decomposition.",
        H("Partial summation for actual Li zero packets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("centered"),
                DeclarationHandle.Create(Prefix + "centered"),
                H("Centered canonical Li first differences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural n, c(n)=lambda(n+1)-lambda(n)-(H(n)-log(2 pi))/2. Lambda denotes the canonical derivative-defined Li coefficient, and H(n) is the nth harmonic number. Both zeroth values are zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("critical-parameter-ne-zero"),
                DeclarationHandle.Create(Prefix + "critical_parameter_ne_zero"),
                H("Critical parameter ne zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t, the critical-line parameter one half plus i times t is nonzero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continuous-a"),
                DeclarationHandle.Create(Prefix + "continuous_a"),
                H("Continuous a"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The complex Cayley amplitude a is continuous on the real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continuous-q"),
                DeclarationHandle.Create(Prefix + "continuous_q"),
                H("Continuous q"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The complex Cayley frequency q is continuous on the real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("kernelslope"),
                DeclarationHandle.Create(Prefix + "kernelSlope"),
                H("KernelSlope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n and real t, the kernel slope is twice the real part of a prime(t) q(t)^n plus a(t)n q(t)^(n-1)qprime(t), with the derivatives expanded in terms of a(t). The natural power n-1 and prefactor n include n=0."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("kernel-hasderivat"),
                DeclarationHandle.Create(Prefix + "kernel_hasDerivAt"),
                H("Kernel hasDerivAt"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n, the paired kernel is differentiable at every real t with derivative kernelSlope(n,t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("deriv-kernel"),
                DeclarationHandle.Create(Prefix + "deriv_kernel"),
                H("Deriv kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n, the derivative function of K(n) equals kernelSlope(n)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continuous-kernel"),
                DeclarationHandle.Create(Prefix + "continuous_kernel"),
                H("Continuous kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each natural n, the paired kernel is continuous on the real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continuous-kernelslope"),
                DeclarationHandle.Create(Prefix + "continuous_kernelSlope"),
                H("Continuous kernelSlope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each natural n, the kernel slope is continuous on the real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continuous-deriv-kernel"),
                DeclarationHandle.Create(Prefix + "continuous_deriv_kernel"),
                H("Continuous deriv kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each natural n, the derivative of the paired kernel is continuous on the real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cut-tendsto"),
                DeclarationHandle.Create(Prefix + "cut_tendsto"),
                H("Cut tendsto"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive-ordinate spectrum S, its finite inclusive cutoff sets increase to the complete index set as the real height tends to infinity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positivezeroequiv"),
                DeclarationHandle.Create(Prefix + "positiveZeroEquiv"),
                H("PositiveZeroEquiv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every exhaustive duplicate-free actual ZeroData presentation Z, the indices with positive imaginary part are in bijection with the actual positive nontrivial zeta zeros. The bijection retains the underlying complex zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("actual-pair-difference"),
                DeclarationHandle.Create(Prefix + "actual_pair_difference"),
                H("Actual pair difference"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Given the standard Riemann Hypothesis, for every natural n and zero index i the difference of paired Li summands at n+1 and n equals m(i)K(n,Im rho(i)) when the ordinate is positive, and zero otherwise."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-kernel-hassum"),
                DeclarationHandle.Create(Prefix + "actual_kernel_hasSum"),
                H("Actual kernel hasSum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Given the standard Riemann Hypothesis and every natural n, the sum over the actual positive zeta spectrum of m(j)K(n,gamma(j)) has value lambda(n+1)-lambda(n). These are the canonical derivative-defined Li coefficients."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-packet-tendsto"),
                DeclarationHandle.Create(Prefix + "actual_packet_tendsto"),
                H("Actual packet tendsto"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Given the standard Riemann Hypothesis and every fixed natural n, the actual inclusive finite zero packet tends to lambda(n+1)-lambda(n) as its real height cutoff tends to infinity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cut-filter"),
                DeclarationHandle.Create(Prefix + "cut_filter"),
                H("Cut filter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real U<=V, filtering the cutoff at V by gamma(j)<=U gives exactly the cutoff at U."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("count-eq-sum-cut"),
                DeclarationHandle.Create(Prefix + "count_eq_sum_cut"),
                H("Count eq sum cut"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real x<=V, the inclusive count N(x) equals the sum over the cutoff at V of m(j) when gamma(j)<=x and zero otherwise."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-count-partial-summation"),
                DeclarationHandle.Create(Prefix + "finite_count_partial_summation"),
                H("Finite count partial summation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S be a spectrum, U<=V real, and f,fprime real functions with f differentiable everywhere with derivative fprime and fprime continuous. The weighted atom sum up to V minus that up to U equals f(V)N(V)-f(U)N(U)-integral_U^V N(t)fprime(t) dt. Both finite atom sums use inclusive upper endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-packet-partial-summation"),
                DeclarationHandle.Create(Prefix + "finite_packet_partial_summation"),
                H("Finite packet partial summation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S, natural n and real U<=V, p(V,n)-p(U,n)=K(n,V)N(V)-K(n,U)N(U)-integral_U^V N(t) Kprime(n,t) dt."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mainterm-hasderivat"),
                DeclarationHandle.Create(Prefix + "mainTerm_hasDerivAt"),
                H("MainTerm hasDerivAt"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At each positive real t the smooth count main term has derivative mainDensity(t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("maindensity-intervalintegrable"),
                DeclarationHandle.Create(Prefix + "mainDensity_intervalIntegrable"),
                H("MainDensity intervalIntegrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The logarithmic main density is interval integrable between every two real endpoints, including intervals containing zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("smooth-intervalintegrable"),
                DeclarationHandle.Create(Prefix + "smooth_intervalIntegrable"),
                H("Smooth intervalIntegrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each natural n, the product of the paired kernel and the main density is interval integrable between arbitrary real endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("smoothhead-sub"),
                DeclarationHandle.Create(Prefix + "smoothHead_sub"),
                H("SmoothHead sub"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural n and arbitrary real U,V, J(V,n)-J(U,n) equals the oriented integral from U to V of K(n,t)mainDensity(t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-discrepancy-identity"),
                DeclarationHandle.Create(Prefix + "finite_discrepancy_identity"),
                H("Finite discrepancy identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S, natural n and real 0<U<=V, p(V,n)-p(U,n)-(J(V,n)-J(U,n)) equals E(V)K(n,V)-E(U)K(n,U)-integral_U^V E(t)Kprime(n,t) dt. The error E uses the same inclusive count as the packet."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-decomposition-of-limits"),
                DeclarationHandle.Create(Prefix + "actual_decomposition_of_limits"),
                H("Actual decomposition of limits"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Given the standard Riemann Hypothesis, a natural n and U>0, assume that E(V)K(n,V) tends to zero, that E(t)Kprime(n,t) is integrable above U, and that J(V,n) tends to H(n)-H(floor(n/2))/2-log(4 pi)/2. Then the actual centered coefficient satisfies c(n)=p(U,n)-J(U,n)+R(U,n)+r(n)."))),
                DescribeRole.Theorem))));
}
