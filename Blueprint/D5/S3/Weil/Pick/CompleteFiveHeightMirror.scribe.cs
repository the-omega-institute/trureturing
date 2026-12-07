using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Pick;

internal sealed class CompleteFiveHeightMirrorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Pick/CompleteFiveHeightMirror.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five imaginary heights detect a mixed mirror residue through a complete positive background and bounded nodal errors.",
        H("Complete backgrounds and correlated nodal errors"),
        Blocks(
            Paragraph(Text(
                "Take the scalar transfer f(z)=1/(i-z)+1/(-i-z), and the five imaginary heights y=(2,9/4,5/2,11/4,3). " +
                "The source Gram is the existing affineMirrorGram for these heights, with arbitrary real affine slope beta. " +
                "Add the full real-pole kernel (1+t squared)/((t-i yj)(t+i yk)), integrated against a finite positive measure eta on the entire real axis. " +
                "The definition poleKernel gives this same kernel in real and imaginary coordinates. The weighted measure may have unbounded support and need not be symmetric. " +
                "For an ordinary Herglotz representation, eta is dnu(t)/(1+t squared); finite eta does not require finite unweighted mass of nu.")),
            Paragraph(Text(
                "For actual complex nodal errors e, add E(j,k)=(e(j)-conjugate(e(k)))/(i(yj+yk)). " +
                "Both coordinates use the same nodal data, so the error is correlated. The matrix completeGram is the source, full background, and this induced error. " +
                "The real direction is q=(80750,-393414,711645,-567226,168245)/13. Its quadratic is the real part of q adjoint times the matrix times q.")),
            Describe.Lean(
                DescribeId.Create("complete-five-height-mirror-obstruction"),
                DeclarationHandle.Create(Module + "five_height_complete_obstruction"),
                H("A uniform negative direction with complete errors and tails"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every real beta, every finite positive measure eta of total mass at most one, and every complex error vector with absolute imaginary component at most 3/10000 in each coordinate, " +
                        "the fixed-direction quadratic of completeGram is at most minus 57119188081/48443850000. In particular the matrix is not positive semidefinite. " +
                        "The margin belongs to this unnormalized direction; an eigenvalue estimate divides it by the squared Euclidean norm of q. " +
                        "The usual stronger assumptions of nonnegative drift, drift plus weighted mass at most one, and complex error norm at most 3/10000 imply these hypotheses.")),
                    Paragraph(Text(
                        "The source quadratic is minus 319321467/10765300, independently of beta because the coordinates of q sum to zero. " +
                        "Writing R(t)=sum qj/(t-i yj), direct rational algebra gives R(t)=19 i t(496 t squared-4391)/(416 product(t-i yj)). " +
                        "The real-pole quadratic is (1+t squared) times the squared norm of R(t), bounded everywhere by 6241/1521. " +
                        "Every complex kernel entry has norm at most one, which establishes integrability for the full measure before interchanging the finite quadratic sum and integral.")),
                    Paragraph(Text(
                        "The uniform scalar bound has a short square certificate. Put x=t squared, D(x)=(x+4)(x+81/16)(x+25/4)(x+121/16)(x+9), " +
                        "N(x)=(19/416) squared times x(x+1)(496x-4391) squared, and Q(x)=1232x cubed-60815x squared+38888x+117315. " +
                        "Then (x+1)((6241/1521)D(x)-N(x))=(Q(x) squared+78x times 1024D(x))/389376. All terms on the right are nonnegative for x at least zero, and D(x) is positive.")),
                    Paragraph(Text(
                        "The exact error quadratic has coefficients (-2018750/507,15212008/845,-107695610/3549,133865336/5915,-3196655/507) multiplying the five imaginary errors. " +
                        "Thus its worst upward change is twice delta times 68669781/1690. Purely real nodal errors vanish on this direction. " +
                        "Combining the source value, the complete mass bound, and delta=3/10000 gives the displayed strict negative margin."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "An ordinary definite theta pairing gives a positive Gram in its own metric. It identifies this meromorphic Gram only through an additional equality of transfers, genuine adjoints, and the correct normalization. " +
                "The negative direction supplies an obstruction to such an identification under the stated complete background and precision bounds; it does not acquire those bounds from arithmetic theta data. " +
                "Translation through a Cayley or de Branges kernel identity also requires the same reflected scalar transfer and nonvanishing gauges. A Krein realization must identify its fundamental symmetry and mixed residue. " +
                "No RH assumption, completed-zeta identity, Petersson response certificate, or change of arithmetic target is part of this theorem.")))));
}
