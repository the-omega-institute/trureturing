using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ExponentialCouplingModulusDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted exponential observation estimates preserve the complete original real marginals.",
        H("Fixed-marginal exponential observations"), Blocks(
            Paragraph(Text("For a real pair (x,y), the bounded distance is min(1,abs(x-y)) and the observation kernel is b(x)b(y)(exp(-cx)-exp(-cy))^2/2. Their integrals are transportDistance and observationCost. Couplings use the existing CostTransport.IsCoupling predicate: both pushed-forward marginals equal the original measure exactly. The tail T(R) is always mu((R,infinity)); an atom at R belongs to the diagonal head, not the strict tail.")),
            Describe.Lean(
                DescribeId.Create("exponential-coupling-asymmetric-cutoff"),
                DeclarationHandle.Create("D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingModulus.asymmetric_cutoff_bound"),
                H("Uniform control over every coupling"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let pi be any probability coupling with both marginals mu, where mu assigns zero mass to negative reals. Fix a measurable b, beta >= 0, c > 0 and positive L,U with L exp(-beta x) <= b(x) <= U exp(-beta x) for every x >= 0. Put C = L^2 (c exp(-c))^2/2. For all real r <= s and t > 0, D(pi) <= T(r)+T(s)+t+exp((beta+2c)r+beta s)J(pi)/(4Ct). No symmetry, moment or atomlessness premise is used.")),
                    Paragraph(Text("Both coordinates are nonnegative almost everywhere by the exact marginal equalities. On this support the kernel lies between zero and U^2/2, so its measurability gives integrability. The distance is measurable and bounded by one. The elementary exponential bound gives C exp(-((beta+2c)min(x,y)+beta max(x,y)))d(x,y)^2 <= j(x,y). The bad region is covered by half the sum of the two r-tail and the two s-tail indicators. Its expectation is at most T(r)+T(s). On the remaining region, the square (d-2t)^2 supplies the stated linear error bound. This finite-cutoff constant need not itself be optimal for the asymptotic coefficient."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exponential-coupling-uniform-tail-quantile"),
                DeclarationHandle.Create("D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingModulus.tail_quantile_uniform_lower"),
                H("Uniform inversion of the original strict tail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any finite real Borel measure with T(R)/(log(R)/R) tending to K > 0, and every fixed eta in (0,1), all sufficiently large real R satisfy Q_R(u) >= (1-eta)R/(1-u) simultaneously for every u in (0,1). Here Q_R is the existing Measure.quantile of the existing conditional measure ProbabilityTheory.cond mu (Ioi R). No new quantile or probability carrier is introduced.")),
                    Paragraph(Text("Positive tail mass follows eventually from the stated limit. For z >= R the conditional CDF is exactly 1-T(z)/T(R), because Iic z and the strict Ioi z form a complementary measurable partition. Two-sided tail envelopes give T(z)/T(R) >= rho R/z with rho > 1-eta. Comparing the CDF at z=(1-eta)R/(1-u) with u yields the uniform bound. The quantile Galois identity is used as an inequality; no equality at an atomic CDF jump is assumed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exponential-coupling-original-tail-reflection"),
                DeclarationHandle.Create("D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingModulus.tail_reflection_bound"),
                H("One coupling with simultaneous cost and distance formulas"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume mu is a probability measure, T(R)/(log(R)/R) tends to K > 0, and b,beta,c,L,U satisfy the stated measurable positive sandwich. For every fixed eta in (0,1), reflectedTailCoupling mu R is an exact probability self-coupling for every sufficiently large real R. Its cost is at most (U^2/2)T(R)exp(-(1-eta)chi R), where chi=(sqrt(beta)+sqrt(beta+2c))^2. Its distance equals T(R) times the integral on (0,1) of min(1,abs(Q_R(u)-Q_R(1-u))). Both estimates refer to this same measure.")),
                    Paragraph(Text("The construction keeps mu restricted to Iic R on the diagonal. It adds the original tail mass times the joint pushforward u -> (Q_R(u),Q_R(1-u)) of uniform rank measure. Reflection preserves that rank measure, and the existing quantile pushforward restores each conditional tail marginal. Multiplying by the original mass restores both original marginals, including every atom. For u below one half, monotonicity orders the two quantiles. The uniform lower bound and the nonnegative-square inequality A/(1-u)+B/u >= (sqrt(A)+sqrt(B))^2, with A=beta+2c and B=beta, give the cost exponent. The other half follows by reflection. Beta zero is included without division by beta."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exponential-coupling-distance-saturation"),
                DeclarationHandle.Create("D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingModulus.tail_reflection_distance_limit"),
                H("Full real-cutoff distance saturation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every probability measure with T(R)/(log(R)/R) tending to K > 0, D(reflectedTailCoupling mu R)/T(R) tends to one as real R tends to infinity. The fixed-scale tail ratio tends to 1/b. Inverting at each fixed rank gives Q_R(u)/R -> 1/(1-u). Except at the single rank u=1/2, the reflected scaled quantiles have different limits, so their unscaled distance eventually exceeds one. Filter dominated convergence on the rank interval, with constant dominator one, proves saturation through the full real filter. A subsequence, first moment, atom spacing bound and atomlessness are unnecessary.")),
                    Paragraph(Text("These are conditional statements about measures and observations. They do not choose a native source law, discharge its counting-to-tail transfer, identify a laboratory two-copy contrast, or prepare a physical coupling. A source-specific application must retain its actual normalizers, complete marginals and observation identity."))),
                DescribeRole.Theorem))));
}
