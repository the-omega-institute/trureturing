using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Cographs;

internal sealed class MannaMandalTuraSeidelGapDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.";

    private static readonly LibraryNoteRef IntervalQuestion =
        LibraryNoteRef.Create("D5/L/QuadraticForms/mannamandaltura2026cographseidelgap");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The closed Seidel interval for positive-block C-graphs.",
        H("The closed Seidel interval for C-graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cograph-seidel-matrix"),
                DeclarationHandle.Create(Owner + "seidel"),
                H("Seidel matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(IntervalQuestion),
                Blocks(Paragraph(Text("For a simple graph G on V, J has every entry equal to one. "
                    + "The real Seidel matrix is J − I − 2A(G), where A(G) is the adjacency matrix."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cograph-closed-seidel-gap"),
                DeclarationHandle.Create(Owner + "result"),
                H("Closed exclusion for both block parities"),
                StatementSource.FromAuthor(Disp(GapFormula())),
                AssessedProvenance.FromRepo(IntervalQuestion),
                Blocks(
                    Paragraph(Text("Here C(a) starts with the edgeless graph on the first block. "
                        + "Each later step complements the disjoint union of the current graph "
                        + "and the clique on the next block. All sizes in the list are positive, "
                        + "and the sum counts the vertices. Both even and odd lists are included. "
                        + "At order one the Seidel spectrum consists of zero.")),
                    Paragraph(Text("The matrix rows give two scalar updates per block pair. "
                        + "By using the partial sums on clique and independent blocks, one obtains "
                        + "a ratio that starts at one and would have to finish at minus one. "
                        + "For 0 ≤ μ < 1, the ratio after each full pair lies strictly between −1 and 0. "
                        + "Above one the positive invariant bound is the spectral parameter minus one. "
                        + "The negative branch stays a strictly greater distance from zero than the "
                        + "terminal empty block permits.")),
                    Paragraph(Text("An odd list starts with an empty clique in the paired equations. "
                        + "For μ < 0, reverse the order of the pairs, swap their block sizes, and send "
                        + "(w, v) to (v, −w). The reversed transfer has parameter −μ, so the "
                        + "nonnegative bounds apply to its states. Reversal moves the leading empty "
                        + "clique to a trailing empty independent block. Both boundaries cover the "
                        + "edgeless or complete case with just one nonempty block."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("manna-mandal-tura-2026-cograph-seidel-gap"),
                    ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("cograph-seidel-gap-sharpness"),
                DeclarationHandle.Create(Owner + "sharp"),
                H("Both endpoints are sharp on even singleton lists"),
                StatementSource.FromAuthor(Disp(SharpFormula())),
                AssessedProvenance.FromRepo(IntervalQuestion),
                Blocks(
                    Paragraph(Text("The all-singleton list with 2k blocks gives a fixed transfer matrix. "
                        + "It has determinant one and trace 2−4/(μ²−1). "
                        + "With θ = π − 2π/(2k−1), the candidate "
                        + "eigenvalue √(1 + cos(π/(2k−1))⁻²) makes the trace 2 cos θ. "
                        + "Starting from (1,1), the terminal sum is zero at step k by the "
                        + "cosine recurrence. The two coordinates reconstructed per step "
                        + "satisfy the actual Seidel row equations and yield a nonzero eigenvector.")),
                    Paragraph(Text("Reversing the transfer gives the negative eigenvalue for the "
                        + "same list. The positive eigenvalues approach √2 from above. "
                        + "Thus any increase of either endpoint's absolute value brings a "
                        + "nontrivial eigenvalue into the interval."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, Formula arg) =>
        new Formula.Apply(F.Id(name), [arg]);

    private static Formula SharpFormula()
    {
        Formula k = F.Id("k");
        Formula x = F.Id("x");
        Formula real = Seq(Mathbb, Grp(F.Id("R")));
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula root = Seq(Sqrt, Grp(D(2)));
        Formula blocks = new Formula.Apply(F.Id("replicate"), [Seq(D(2), Sp, Cdot, Sp, k), D(1)]);
        Formula spectrum = Call("spec", Call("S", Call("C", blocks)));
        return Seq(Forall, Sp, Varepsilon, Sp, Colon, Sp, real, Comma, Sp, D(0), Sp, Lt, Sp,
            Varepsilon, Sp, Rightarrow, Sp, Exists, Sp, k, Sp, Colon, Sp, nat, Comma, Sp,
            D(2), Sp, Leq, Sp, k, Sp, Land, Sp, Open, Exists, Sp, x, Sp, Colon, Sp, real, Comma, Sp,
            root, Sp, Lt, Sp, x, Sp, Land, Sp, x, Sp, Lt, Sp, root, Sp, Plus, Sp, Varepsilon,
            Sp, Land, Sp, x, Sp, InMacro, Sp, spectrum, Sp, Land, Sp,
            Minus, x, Sp, InMacro, Sp, spectrum, Close);
    }

    private static Formula GapFormula()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula x = F.Id("x");
        Formula real = Seq(Mathbb, Grp(F.Id("R")));
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula root = Seq(Sqrt, Grp(D(2)));
        return Seq(Forall, Sp, a, Sp, Colon, Sp, Call("List", nat), Comma, Sp,
            Open, Forall, Sp, b, Sp, InMacro, Sp, a, Comma, Sp, D(0), Sp, Lt, Sp, b, Close,
            Sp, Rightarrow, Sp, D(2), Sp, Leq, Sp, Call("sum", a), Sp, Rightarrow, Sp,
            Forall, Sp, x, Sp, Colon, Sp, real, Comma, Sp,
            x, Sp, InMacro, Sp, Call("spec", Call("S", Call("C", a))), Sp, Rightarrow, Sp,
            Minus, root, Sp, Leq, Sp, x, Sp, Rightarrow, Sp, x, Sp, Leq, Sp, root,
            Sp, Rightarrow, Sp, x, Sp, Eq, Sp, Minus, D(1), Sp, Lor, Sp, x, Sp, Eq, Sp, D(1));
    }
}
