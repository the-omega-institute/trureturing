using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.FiniteMode;

internal sealed class OppositeTurnHeatDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Opposite-turn Three-radius Gram Certificate",
        H("Opposite-turn Three-radius Gram Certificate"),
        Blocks(Describe.Lean(
            DescribeId.Create("three-radius-certificate"),
            DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/OppositeTurnHeat.three_radius_certificate"),
            H("Infinite positive tail and the full complex mixed entry"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("For any finite source-coordinate type, let A and B be complex square matrices and T(k) positive semidefinite matrices with summable elementwise supremum norms. Put q(k)=2^(-(3+k)) and M(n)=A+2^(-n) B+sum_k q(k)^n T(k). The theorem proves Z(n)=2 M(n+1)-M(n)=A-S(n), where S(n)=sum_k (1-2 q(k)) q(k)^n T(k) is positive semidefinite and S(n+1) is at most S(n)/8 in Loewner order. The energy-5 block B cancels exactly, with no estimate, sign or Hermitian assumption on B. The conclusions concern differences from A, so they do not require A to be positive or Hermitian either.")),
                Paragraph(Text("The measured endpoints are L=Z(n+1) and U=(8 Z(n+1)-Z(n))/7. For every natural n the theorem proves L <= A <= U in Loewner order. With C=(L+U)/2 and D=(U-L)/2, D is positive semidefinite and, for every pair i,j, norm((A-C)(i,j))^2 <= re(D(i,i))*re(D(j,j)). This bounds the complete complex entry, including its imaginary part. It allows singular and zero D, nonorthogonal actual E/T outputs, arbitrary multiplicities and infinitely many nonzero T(k). There is no finite-tail cutoff and no division by D.")),
                Paragraph(Text("The disk proof uses the positive matrices D+(A-C)=A-L and D-(A-C)=U-A. A positive two-by-two principal compression bounds each complex entry by the geometric mean of its diagonal entries. The triangle inequality and scalar Cauchy-Schwarz combine the two bounds without a support inverse. Mathlib supplies positivity of principal compressions and their determinants, ordered infinite sums, and absolute-summability comparison.")),
                Paragraph(Text("The same theorem derives the exact three-measurement formulas C=(M(n)-17 M(n+1)+30 M(n+2))/14 and D=(M(n)-3 M(n+1)+2 M(n+2))/14. Thus the certificate uses three consecutive dyadic radii. For the physical heat interpretation take n at least one, so all three radii are strictly positive and less than one.")),
                Paragraph(Text("For the original balanced 13 cut retain the four named joins P123, Q243, P142 and Q134, the opposite/right H30 and ordinary/left K23 incidences at Q134, the actual E and T=sqrt(3) v p_P v^(-1) j source maps, and the identity on the entangled spectator. In a supplied normal spectral realization let N=3(H_p+H_o), V=exp(2 pi i H_p) exp(-2 pi i H_o), a=zeta or its inverse, and P_a=(1+a^(-1)V+a V*)/3. The intended measured Gram is (G(x)+a^(-1)K(x)+a K(x)*)/3, using the adjoint of the entire source matrix. Taking only re(K_ET) would discard mixed information. At x=2^(-n), normalize by 2^(4n); A is the N=4 projected source Gram, B the N=5 Gram, and T(k) the N=7+k Gram. These identifications, the absence of lower energies and N=6, and summability must be supplied by the representation.")),
                Paragraph(Text("The formal certificate does not construct that spectral representation, calibrate the scalar lift phase, identify the physical Q134 contour with the represented normal-circle turns, or compute the numerical original E/T source readouts. For a verified common p-cuff plane reflected stress realization, the external descendant comparison would identify the bottom mixed translation residual at (2,1) with -(10/3) A_ET for a=zeta. That comparison remains a separate premise. The present theorem supplies a complex confidence disk for A_ET once the stated spectral data and measurements are supplied."))),
            DescribeRole.Theorem))));
}
