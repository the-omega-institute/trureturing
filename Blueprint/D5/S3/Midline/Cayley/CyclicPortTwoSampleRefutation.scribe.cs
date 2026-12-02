using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Midline.Cayley;

internal sealed class CyclicPortTwoSampleRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Midline/Cayley/CyclicPortTwoSampleRefutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two samples of a cyclic spectral port can leave the inverse reading undetermined even when the ordinary trace, probe mass and first moment are known.",
        H("Ordinary trace and a cyclic port carry different spectral weights"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cyclic-port-square-root-probe"),
                DeclarationHandle.Create(Module + "probe"),
                H("A probe from its squared coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real triple p, the probe has coordinates sqrt(p_i). For nonnegative p_i, its squared norm is the sum of p_i. The criterion uses strictly positive p_i, so every probe coordinate is nonzero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cyclic-port-shifted-reading"),
                DeclarationHandle.Create(Module + "portReading"),
                H("A genuine matrix resolvent reading"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let G be the diagonal matrix with real entries x_i and let v be the probe. The reading at t is the real inner product of v with (G+tI) inverse applied to v. " +
                    "For nonnegative p_i, positive x_i and nonnegative t this is the sum of p_i/(x_i+t). Positivity makes every shifted matrix invertible, so the formula uses the ordinary nonsingular inverse."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cyclic-port-two-sample-claim"),
                DeclarationHandle.Create(Module + "claim"),
                H("A proposed two-sample reconstruction criterion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The criterion quantifies over two positive real triples of pairwise distinct spectral values and two strictly positive triples of squared probe coordinates. " +
                    "It assumes equal ordinary matrix traces, equal probe norms squared, equal probe first moments, and equal port readings at shifts one and two. It concludes equality of the port readings at zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cyclic-port-two-sample-refutation"),
                DeclarationHandle.Create(Module + "result"),
                H("Two fully visible spectra refute the criterion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take spectral values (1,3,5) with squared probe coordinates (3/32,9/4,21/32), and spectral values (2,3,4) with squared probe coordinates (3/4,3/8,15/8). " +
                    "Both diagonal matrices are positive definite and have trace 9. Both probe masses are 3, both probe first moments are 81/8, and the common readings at shifts one and two are 23/32 and 23/40. " +
                    "At zero the readings are 39/40 and 31/32, separated by 1/160. " +
                    "All spectral values in either system are distinct and all probe coordinates are nonzero. The columns v,Gv,G squared v have determinant equal to the product of the probe coordinates times the nonzero Vandermonde determinant, so both probes are cyclic."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For nonnegative t, the difference of the two port functions is (3/8)(t-1)(t-2) divided by the product of t+j for j from one through five. " +
                "Extend W by its complex rational formula. For the self-adjoint chiral matrix with off-diagonal blocks G to the one-half power and its adjoint, the source probe has Weyl function m(z)=z W(-z squared) in the upper half-plane. " +
                "The two Weyl functions agree at i and i times sqrt(2). Hence their entire two-node Nevanlinna Grams and their scattering values (m-i)/(m+i) agree at these nodes, although the spectral divisors differ. " +
                "These are mathematical consequences of the displayed finite rational systems. They assert no identity with a completed-zeta function.")),
            Paragraph(Text(
                "Ordinary resolvent trace assigns one unit of weight to each eigenvalue copy. For a positive semidefinite cubic spectrum, known ordinary trace and two distinct positive ordinary resolvent-trace samples recover the remaining two coefficients of the shifted determinant. " +
                "Indeed, writing F for the resolvent trace and S for the known trace, the two equations have coefficients g(t)=t-1/F(t). For a less than b, their coefficient difference is (b-a) times the sum of u_i v_j over unequal i,j, divided by the product of the two reciprocal sums, where u_i=1/(a+x_i) and v_i=1/(b+x_i). Every term is positive. " +
                "The counterexample concerns arbitrary probe weights, which are not the unit counting weights of this ordinary-trace argument.")),
            Paragraph(Text(
                "In Alpoge's definite unitary kernels, New.Kernel.raises bounds a p-adic gauge by max(c,0) times the source gauge; New.Rows.IsModKernelScale controls integrality and the magnitudes of complex conjugates of scaled kernels. " +
                "For a theta lift T, the Hilbert Gram is T adjoint composed with T in the original Hermitian metrics. New.Data.coe_adjoint_singleLift identifies the adjoint with normalized theta descent, including reciprocal automorphism masses. " +
                "New.Data.exists_adjoint_singleLift_comp_eq expresses this Gram as (c times twistFactor) times the Rallis operator, with c a nonzero complex number. A positive real normalization needs a separate sign statement. " +
                "A selected source vector gives a weighted resolvent reading of the theta Gram, while the ordinary resolvent trace sums every orthonormal source direction. Cyclicity of one probe does not make these weights equal. " +
                "The finite countermodel isolates this distinction; an independent arithmetic spectral construction and an identity controlling its limit remain additional obligations.")))));
}
