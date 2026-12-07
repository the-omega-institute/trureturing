using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Modules;

internal sealed class TwistedCommutatorSecondDifferenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "TwistedCommutatorSecondDifference", H("Fractional commutators at fixed total mode index"), Blocks(
            Paragraph(Text("Let μ_j be the ordinary bilinear source products on a complex vector space W, and let ν_r map source states linearly to endomorphisms of a complex vector space M, for rational r. No dimension, grading or positivity is assumed. Fix a, b in W and rational m, n. On the single admissible integer coset assume the twisted commutator formula [ν_(m+k)(b), ν_(n−k)(a)] = Σ_j binomial(m+k,j) ν_(m+n−j)(μ_j(b,a)) for every integer k, and μ_j(b,a) = 0 for j ≥ N+2. The binomial is the falling-factorial polynomial Ring.choose, including at negative and fractional arguments. Its coefficients need not vanish above the first mode index; finite support comes from the source products.")),
            Describe.Lean(
                DescribeId.Create("binomial-transform-second-difference"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/Modules/TwistedCommutatorSecondDifference.binomial_transform_second_difference"),
                H("A vector-valued finite binomial transform"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any complex vector space E, sequence q_j in E, natural N and complex z, put T(z) = Σ_(j<N+2) binomial(z,j) q_j. Then T(z+1)+T(z−1)−2T(z) = Σ_(j<N) binomial(z−1,j) q_(j+2). This includes N=0, when the residual sum is empty.")),
                    Paragraph(Text("Pascal's identity applied three times gives binomial(z+1,j+2)+binomial(z−1,j+2)−2binomial(z,j+2) = binomial(z−1,j). The degree-zero and degree-one coefficients have zero second difference. Distribute the finite sums and split off those first two summands."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-total-commutator-second-difference"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/Modules/TwistedCommutatorSecondDifference.fixed_total_commutator_second_difference"),
                H("The operator projection"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write C(k) = [ν_(m+k)(b), ν_(n−k)(a)]. As endomorphisms of M, C(1)+C(−1)−2C(0) = Σ_(j<N) binomial(m−1,j) ν_(m+n−j−2)(μ_(j+2)(b,a)). The two unknown source products μ_0 and μ_1 disappear without a scalar pairing or a choice of basis. The support of each original summand lies in the same range N+2, by source truncation and linearity. The finite transform therefore applies in E = End(M), with q_j = ν_(m+n−j)(μ_j(b,a)). The fixed total m+n is essential.")),
                    Paragraph(Text("For the neutral weight-three application set m=2+t, n=2−t and N=4. Assume μ_5(b,a)=1, μ_4(b,a)=0, μ_3(b,a)=ω/12 and μ_2(b,a)=Tω/24, with μ_j(b,a)=0 for j≥6. Assume the same action satisfies ν_(−1)(1)=I, ν_1(ω)=L_0 and ν_2(Tω)=−2L_0. The projection gives C(1)+C(−1)−2C(0) = (t/12)L_0 + binomial(t+1,3)I. The coefficient t/12 follows by combining −L_0/12 with (t+1)L_0/12. These are the Ward coefficients for c=72; their derivation from a VOA is a separate premise.")),
                    Paragraph(Text("If L_0 x=hx, the neutral right side is t(2t²+h−2)x/12. At (t,h)=(3/23,66/23) and (1/23,68/23) its coefficients are respectively 239/24334 and 127/36501. With a[t]=ν_(2−t)(a), the four spectral vanishings a[s]x=b[−s]x=a[s−1]x=b[−s−1]x=0 turn the left side into b[−s−1]a[s+1]x−a[s−1]b[1−s]x. The first composition passes through weight 4; the other passes through weight 4−2s. A positive norm conclusion additionally needs a positive unitary structure and the adjoint law.")),
                    Paragraph(Text("For the mixed charged application let s_1=1/23, s_3=3/23, δ=2/23, m=2+s_1, n=2−s_3 and N=1. If μ_j(b_1,a_3)=0 for j≥3, the residual sum has one term: C(1)+C(−1)−2C(0)=ν_(2−δ)(μ_2(b_1,a_3)). With c=μ_2(b_1,a_3), this is precisely c[δ], the fractional mode of the ordinary weight-three product. Applying to x_3 and using a_3[s_3]x_3=b_1[−s_1]x_3=a_3[s_3−1]x_3=b_1[−s_1−1]x_3=0 gives b_1[−s_1−1]a_3[s_3+1]x_3−a_3[s_3−1]b_1[1−s_1]x_3=c[δ]x_3. The two intermediate weights are 4 and 88/23, and the target weight is 68/23.")),
                    Paragraph(Text("The order-23 interpretation assumes the reverse twisted modules, their spectrum, the commutator specialization of twisted Jacobi, and the stated Ward and vacuum laws. The identities constrain their actual operators; they do not construct those modules, establish all intertwiner associativity, or construct a unitary extremal holomorphic VOA of central charge 72."))),
                DescribeRole.Theorem))));
}
