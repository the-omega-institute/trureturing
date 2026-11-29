using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Midline.Cayley;

internal sealed class StationaryResolventInterpolationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Midline/Cayley/StationaryResolventInterpolation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit uniform bracket perturbation produces positive spectral twins with prescribed resolvent matches without an RH premise.",
        H("Positive spectral twins with prescribed resolvent matches"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unique-monic-stationary-resolvent-interpolant"),
                DeclarationHandle.Create(Module + "exists_unique_monic_stationary_interpolant"),
                H("The nodes determine one monic stationary interpolant"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let b be real, let s be a finite set contained in the open half-line x>b, and put m=card(s). Let P be a real polynomial whose derivatives of every order from zero through m+1 are strictly positive throughout that half-line. " +
                        "There exists exactly one monic real polynomial H of degree m such that H'P-HP' vanishes on the half-line exactly at the nodes of s. Since P is positive there, these are precisely the stationary points of H/P. " +
                        "The empty node set is included and gives H=1. A negative b includes the parameter zero; the conclusion then excludes a stationary point at zero whenever zero is absent from s.")),
                    Paragraph(Text(
                        "Consider the linear map sending a polynomial q of degree less than m to the m values of q'P-qP' at the nodes. The stationary-ratio zero bound makes this map injective: a nonzero kernel element would have at least m stationary points but degree less than m. " +
                        "The domain and codomain both have dimension m, so the map is surjective. Solve for q to cancel the sampled values of the leading term X to the power m, and set H=X to the power m plus q. This constructs a monic polynomial of the required degree without choosing a normalization scalar. " +
                        "An additional stationary point would contradict the same zero bound applied to the enlarged set. The difference of two monic candidates has degree less than m, so the bound also proves uniqueness. " +
                        "Translation by b reduces the zero bound on x>b to the positive half-line and commutes with every polynomial derivative. The highest derivative condition cannot in general be reduced to order m: for b=0, s={1} and P=X+1, every monic linear H=X+c gives the constant stationary numerator 1-c, which cannot vanish exactly at the single node."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bracket-certified-positive-resolvent-twin"),
                DeclarationHandle.Create(Module + "exists_positive_spectral_twin"),
                H("A common endpoint radius realizes a positive spectral twin"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let P be monic of degree n. Let s contain m distinct positive parameters, with m+2 at most n. " +
                        "Suppose n pairwise disjoint open intervals (u_j,v_j) have u_j<v_j<=0 and strict opposite endpoint signs for P. There exist a different monic degree-n polynomial Q and distinct positive numbers mu_j in (-v_j,-u_j) such that Q is the product of X+mu_j. " +
                        "The coefficient of degree n-1 is unchanged. For every nonnegative x, Q'(x)/Q(x) equals P'(x)/P(x) exactly when x belongs to s. In particular, the readings at zero differ.")),
                    Paragraph(Text(
                        "The brackets first give n distinct negative roots of P, exhausting its degree. Set b to their largest root. Then b<0, and the product formula for iterated derivatives makes every derivative through order n strictly positive on x>b. Thus the stationary interpolant H is available without any additional positivity hypothesis. Collect all interval endpoints in a finite set B. Every P(a) at an endpoint is nonzero. Let delta be the minimum over B of |P(a)| divided by 1+|H(a)|, and take e=delta/2. " +
                        "This common radius is positive and gives |eH(a)|<|P(a)| simultaneously at every endpoint. Hence Q=P+eH preserves every endpoint sign. The intermediate value theorem gives one negative root in each interval; disjointness makes the roots distinct, and degree n exhausts all roots. " +
                        "Monicity then gives the product factorization. The degree bound on H preserves the top two coefficients. Positivity of both denominator polynomials on nonnegative arguments and the exact stationary zero set give the matching equivalence.")),
                    Paragraph(Text(
                        "The intervals are supplied as explicit sign certificates. The statement does not construct those certificates from an arbitrary simple spectrum or assert a quantified label-distance bound. It also identifies no arithmetic spectral operator."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For a strictly positive finite spectrum, the polynomial P(t) is the product of t+lambda over the eigenvalue copies, and its logarithmic derivative is the ordinary resolvent trace F(t). Its derivatives through its degree remain positive on any half-line to the right of the largest negative spectral pole. " +
                "For a real scalar e, put Q=P+eH. Wherever P and Q are nonzero, the difference Q'/Q-P'/P equals e times (H'P-HP') divided by PQ. Thus nonzero e preserves the prescribed observations and introduces no additional matching point on the chosen half-line where Q is nonzero. " +
                "When m is at most degree P minus two, the perturbation preserves the leading and trace coefficients. The bracket criterion supplies real negative simple roots by an explicit common perturbation bound.")),
            Paragraph(Text(
                "The theta-kernel bounds and complex Hilbert positivity occupy different roles. In Alpoge's definite unitary kernels, New.Kernel.raises in ThetaLiftGauge bounds a p-adic ultrametric gauge. New.Rows.IsModKernelScale in DefiniteKernelSize controls scaled p-adic integrality and archimedean conjugate sizes. " +
                "New.Data.inner_singleLift uses the source Petersson product and the target automorphism-weighted class-sum inner product. With exactly those metrics, New.Data.coe_adjoint_singleLift identifies normalized descent, including reciprocal automorphism masses. New.Data.exists_adjoint_singleLift_comp_eq supplies a nonzero complex c and identifies T adjoint composed with T with a Rallis operator multiplied by c times twistFactor. The definition New.DescentPair.twistFactor is a product of nonzero residue-field cardinalities and factors 1-q^(-i), with q>1 and i>=1; hence the complete scalar is nonzero. The operator identity does not assert that c is positive real. The compact edition states adjointness in Data.inner_auxLift and the norm identity in Data.auxLift_injective_and_hasSum_inner, retaining the nonzero scalar A times AuxPair.gramFactor. Applying the twin criterion to a theta Gram requires the additional positive simple-root bracket hypotheses in the theorem.")),
            Paragraph(Text(
                "Let M represent the source Petersson metric and let N represent the target class-sum metric, both positive definite Hermitian. Under the standard-space, weight and level hypotheses of classSum_gramForm_eq_mul_petersson, the target class-sum metric is rho times the target Petersson metric, where rho is stdLevelIndex(K) times card(WeylIndex). Keeping the source metric fixed and replacing the target metric by the unscaled Petersson metric divides the Gram by rho. Thus its determinant polynomial becomes rho^(-n) P(rho t), and its ordinary resolvent trace becomes rho F(rho t); the scale must be retained when translating readings. For the actual metric matrices M and N, the coordinate adjoint is M inverse times T conjugate-transpose times N. The map T-hat=N to the power one-half times T times M to the power minus one-half has the Euclidean Gram T-hat conjugate-transpose composed with T-hat. " +
                "This Gram is similar to T adjoint composed with T and preserves its ordinary determinant polynomial and shifted resolvent traces. The endomorphism trace is basis-independent. Expressing it as a sum of quadratic probe readings requires an orthonormal source basis; unnormalized coordinate probes introduce metric weights.")),
            Paragraph(Text(
                "For that positive Gram G with source dimension n at least two, the chiral self-adjoint block operator with off-diagonal blocks T-hat and its adjoint has summed source Weyl function m(z)=z Tr((G-z squared I) inverse), using the resolvent convention (D-zI) inverse. For t>0, at z=i sqrt(t), it equals i sqrt(t) F(t). " +
                "For s,r>0, the resulting Pick entry at imaginary nodes i s and i r is (s F(s squared)+r F(r squared))/(s+r), so these Pick matrices depend only on the sampled ordinary traces. The twin criterion therefore preserves the complete finite Pick matrix and the sampled Cayley ratios while changing the spectral polynomial. The real-shift resolvent Gram K(s,r)=Tr((G+sI) inverse times (G+rI) inverse) has diagonal equal to minus the derivative of F at the node, a different observation from the sampled value of F. The finite self-adjoint resolvent identity makes the imaginary part of m positive in the upper half-plane, and its Pick matrices are positive semidefinite. The Cayley ratio S=(m-i)/(m+i) is contractive there and has modulus one at regular real arguments. The spectral presentation is A(z)=P(-z squared) and B(z)=z times P derivative evaluated at -z squared; common factors are removed to obtain a coprime representation m=B/A. Distinct positive eigenvalues make this presentation coprime already. Then E=B+iA has E sharp divided by E equal to S, and in the upper half-plane, where reduced A is nonzero, |E| squared minus |E sharp| squared equals 4|A| squared times the imaginary part of m. This is the Hermite-Biehler positivity condition. " +
                "For a strictly positive simple spectrum, the polynomial pair needs no cancellation. The symmetric Herglotz measure has mass one-half at each of the two points plus or minus the square root of every eigenvalue. Its pushforward under squaring is the original unit counting measure. The identity B=-A derivative/2 encodes these fixed masses; general Hermite-Biehler positivity alone does not impose them. With the usual de Branges norm, the raw reproducing kernel at imaginary nodes i s and i r equals P(s squared) times P(r squared) divided by pi times the Pick entry. Thus equality of these Pick matrices preserves the normalized kernel data, while the raw kernel amplitudes can differ. " +
                "These finite correspondences retain the metric and counting weights. They supply no arithmetic spectral divisor or limiting completed-zeta logarithmic-derivative identity.")))));
}
