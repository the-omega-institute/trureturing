using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Midline.Cayley;

internal sealed class TwistedCycleSampleRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Midline/Cayley/TwistedCycleSampleRefutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A unitary boundary phase is invisible to two regular real resolvent-trace samples, even with a common principal compression and two known trace moments.",
        H("A positive operator ambiguity at critical real samples"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("twisted-cycle-actual-resolvent"),
                DeclarationHandle.Create(Module + "resolvent"),
                H("The shifted matrix inverse"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a complex three-by-three matrix A and a real shift t, the resolvent is the matrix inverse of A+tI. The criterion requires the relevant determinants to be nonzero, so every sample used in the counterexample is a nonsingular inverse."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("twisted-cycle-reconstruction-claim"),
                DeclarationHandle.Create(Module + "claim"),
                H("A proposed reconstruction from two real samples"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The proposed criterion quantifies over positive definite complex three-by-three matrices A and B and distinct real numbers a and b. It assumes equal ordinary traces, equal traces of the squares, and equal principal compressions to coordinates one and two. All four shifted determinants at a and b are nonzero, and the ordinary resolvent traces agree at each shift. The proposed conclusion is equality of the ordinary inverse traces."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("twisted-cycle-reconstruction-refutation"),
                DeclarationHandle.Create(Module + "result"),
                H("An explicit positive Gram counterexample"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let U have columns (0,1,0), (0,0,1) and (eta,0,0), where eta has complex modulus one. Set G=2I-(U+U adjoint)/2. The identity G=I+(I-U) adjoint times (I-U)/2 proves positive definiteness directly. Equivalently, G is the Gram of the map sending x to the pair (x,(I-U)x/sqrt(2)). Take eta=(3+4i)/5 and eta=(5+12i)/13.")),
                    Paragraph(Text(
                        "Both operators have trace 6 and second trace moment 27/2. Their principal compression to coordinates one and two is the fixed matrix with diagonal 2 and offdiagonal entries -1/2. With r the real part of eta and the convention P(t)=det(tI+G), the determinant is t cubed plus 6t squared plus 45t/4 plus (26-r)/4. Its derivative is 3(t+5/2)(t+3/2). The ordinary resolvent trace is P'(t)/P(t) at every regular shift.")),
                    Paragraph(Text(
                        "At a=-5/2 the determinants are 1/10 and 2/13; at b=-3/2 they are -2/5 and -9/26. Thus both shifts are distinct and regular for both operators, and all four ordinary resolvent traces are zero. At shift zero the ordinary inverse traces are 225/127 and 65/37, differing by 70/4699. These positive operators therefore refute the proposed reconstruction criterion. The real sample nodes lie between spectral poles; positivity does not make them positive exterior shifts."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The failure comes from a constant determinant coefficient that the critical samples cannot see. A real resolvent Gram diagonal retains additional information. Writing R(t)=(G+tI) inverse, its Hilbert-Schmidt norm squared is tr(R(t) adjoint times R(t)). At a regular critical node it equals -P''(t)/P(t): differentiation of P'/P gives minus tr(R(t) squared), and R(t) is Hermitian. The displayed pair gives Gram readings 30 and 39/2 at -5/2, and 15/2 and 26/3 at -3/2. These unequal readings distinguish the two operators; they are not part of the equal sample data. For -1<r<1 the family has g(-5/2)=12/(1-r), so one such diagonal determines r. This identity is an algebraic explanation of the repair, rather than a claim that two scalar values determine a general operator.")),
            Paragraph(Text(
                "The same finite operator has a direct Hermite-Biehler interpretation. Set m=-P'/P, E=P+iP', and E sharp(z)=conj(E(conj(z))). For a nonconstant real polynomial with simple real roots, m has positive imaginary part in the upper half-plane, E has no zero there and its reflected polynomial E sharp has smaller modulus. The quotient S=E sharp/E=(P-iP')/(P+iP') is a Schur scattering function. At a regular critical node S=1 for every member of the family, while S'=2i g records the varying Gram diagonal. Define K_m(z,w)=(m(z)-conj(m(w)))/(z-conj(w)). For the normalization K_E(z,w)=(E(z)conj(E(w))-E sharp(z)conj(E sharp(w)))/(2 pi i(conj(w)-z)), one has K_E=P(z)conj(P(w))K_m/pi. Thus positivity and equal boundary scattering values omit the diagonal information relevant to this ambiguity.")),
            Paragraph(Text(
                "In Alpoge's definite unitary theta kernels, membership in New.Kernel.raises(d,d',c) means that for every finite adelic g,h and vector xi, the p-adic gauge at h*d' of jetMap(omega(g,h)Phi)xi is at most max(c,0) times the gauge at g*d of xi. For standard definite spaces, a modulus and a residue-matrix datum Psi, New.Rows.jet_jetSeries_pairWeil_vacuumDatum applies to a homogeneous polynomial Q of degree d. Its jet at Taylor parameter t of the scaled vacuumDatum s times Phi, translated by (1,g) and (1,h) with trivial archimedean components, equals s times t to the power d times modKernelStdSpace. These Taylor jets are different observations from the spectral resolvent derivatives above.")),
            Paragraph(Text(
                "New.Rows.IsModKernelScale(D,d,c) concerns the scaled kernel c times modKernelStdSpace. Its local clause assumes characters of the specified weights, homogeneous Q of degree d, a modulus containing q times D.M squared, values of Psi integral away from q, a prime p coprime to q, finite points g,h integral above p, and p-integral coefficients of Q; the resulting p-adic norm is at most one. Its archimedean clause assumes both ranks at most D.gap, d at most D.M, the specified character weights, a modulus containing D.M squared, and homogeneous Q. A bounds all complex-automorphism conjugates of Psi, while B bounds the modulus of sigma(Q(z)) on the polydisc where every modulus of sigma(z_i) is at most D.M to the fourth power. Then the modulus of sigma(c times modKernelStdSpace) is at most exp(D.x1) times A times B. This clause allows arbitrary finite points g,h.")),
            Paragraph(Text(
                "New.Parameters.IsJetConjugation(V,sigma,t,b,L) is a contract for a sigma-semilinear map L on the Schwartz space, where sigma fixes K(P). The equation norm(t) squared equals the reciprocal of P.bigOmega(s) concerns the target Taylor parameter t. For f in V.finitePart, the jets of Lf at t are the sigma-conjugates of the jets of f at P.jetScale(s), with the prescribed permutation of infinite places. The contract also preserves V.finitePart and scales its finite translation law by b, including the additive-character law with factor b times its conjugate. Neither this semilinear transport nor a p-adic gauge bound is a complex Hilbert adjoint.")),
            Paragraph(Text(
                "For a valid single-lift index, the Hilbert dictionary starts instead with New.Data.inner_singleLift and New.Data.coe_adjoint_singleLift: theta descent, including reciprocal automorphism masses, is the adjoint in the specified Petersson and class-sum metrics. The resulting finite source operator is T adjoint composed with T. New.Space.classSum_gramForm_eq_mul_petersson gives classSum=rho times Petersson for standard spaces, matching Harish-Chandra parameter, common level and finite-order character, where rho is the level index times the Weyl dimension. Once rho is positive, changing only the target metric gives G_Pet=G_class/rho. In dimension n this yields P_Pet(t)=rho to the power minus n times P_class(rho t), F_Pet(t)=rho F_class(rho t), and g_Pet(t)=rho squared g_class(rho t). The critical nodes scale by the reciprocal of rho, and the same missing-diagonal obstruction persists.")),
            Paragraph(Text(
                "These are finite spectral and metric relations. The matrices are not asserted to be particular arithmetic theta lifts. A limiting arithmetic self-adjoint operator, convergence of traces and determinants, and identification of its spectral divisor with completed zeta remain separate missing bridges. No Riemann-hypothesis assumption is used in the counterexample, and it supplies no proof of RH.")))));
}
