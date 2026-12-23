using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Repulsion;

internal sealed class GeometricSpectralCompletionDocument : IScribeDocumentDefinition
{
    private static Formula Id(string s) => F.Id(s);
    private static Formula Join(Formula[] xs) => xs.Length switch {
        0 => Seq(), 1 => xs[0],
        _ => Seq(xs[0], Comma, Sp, Join(xs[1..])) };
    private static Formula Call(string s, params Formula[] xs) =>
        Seq(Id(s), Open, Join(xs), Close);
    private static Formula All(string s, Formula type, Formula body) =>
        Seq(Forall, Sp, Id(s), InMacro, Sp, type, Comma, Sp, body);
    private static Formula Real => Seq(Mathbb, Grp(Id("R")));
    private static Formula Nat => Seq(Mathbb, Grp(Id("N")));
    private static Formula Quarter => Seq(Frac, Grp(D(1)), Grp(D(4)));
    private static Formula Weight => Seq(Frac, Grp(D(1)),
        Grp(Call("s", Id("n")), Plus, Quarter));
    private static Formula Tail => Call("g", Id("K"));
    private static Formula TailBound => Seq(Frac,
        Grp(D(2), Open, Id("N"), Plus, D(1), Close),
        Grp(Id("K"), Plus, Quarter));
    private static Formula Statement =>
        All("r", Real, All("H", Real, All("b", Real, All("N", Nat,
        Seq(Open,
            D(0), Lt, Id("r"), Land, Sp, D(0), Le, Sp, Id("H"), Land, Sp,
            D(2), Le, Sp, Id("N"), Land, Sp,
            Frac, Grp(Id("r")), Grp(Id("N")), Lt,
            Frac, Grp(D(1)), Grp(Id("H"), Plus, Quarter), Close,
            Rightarrow, Sp, Exists, Sp, Id("s"), Colon, Nat, To, Sp, Real, Comma, Sp,
            Open,
            All("n", Nat, Seq(Id("H"), Lt, Call("s", Id("n")),
                Land, Sp, Call("s", Id("n")), Neq, Sp, Id("b"))), Close, Land, Sp,
            Call("StrictMono", Id("s")), Land, Sp,
            Open, All("X", Real, Call("Finite",
                Seq(OpenBrace, Id("n"), InMacro, Sp, Nat, Mid, Sp,
                    Call("s", Id("n")), Le, Sp, Id("X"), CloseBrace))), Close, Land, Sp,
            Call("HasSum", Seq(Id("n"), Mapsto, Sp, Weight), Id("r")), Land, Sp,
            All("K", Real, Seq(D(0), Lt, Id("K"), Rightarrow, Sp,
                Call("Summable", Tail), Land, Sp,
                Sum, Underscore, Grp(Id("n"), Eq, D(0)), Caret, Grp(Infty), Sp,
                Call("g", Id("K"), Id("n")), Lt, TailBound)))))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An infinite abstract spectral completion with prescribed mass and a uniform strict cutoff tail.",
        H("Target-Avoiding Geometric Spectral Completion"),
        Blocks(
            Paragraph(Text(
                "Use squared positive ordinates s(n). The critical-line conjugate pair "
                + "1/2 plus or minus i*sqrt(s(n)) has first-Li mass 1/(s(n)+1/4) "
                + "and reciprocal square mass 2/(s(n)+1/4) when both points are simple. "
                + "For a real cutoff K, let g(K,n) equal 2/(s(n)+1/4) if K<s(n), "
                + "and zero otherwise. The notation g(K) denotes the sequence n mapped to g(K,n).")),
            Describe.Lean(
                DescribeId.Create("exists-completion"),
                DeclarationHandle.Create("D5/S3/Zeros/Repulsion/GeometricSpectralCompletion.exists_completion"),
                H("One support realizes all conditions simultaneously"),
                StatementSource.FromAuthor(Disp(Statement)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For D=N or N+1, put a(n)=r/D*((D-1)/D)^n and "
                        + "s(n)=1/a(n)-1/4. The weights are positive, strictly decreasing, "
                        + "tend to zero and have sum exactly r. The initial-weight bound "
                        + "puts every squared ordinate strictly above H. Consequently "
                        + "the squared ordinates strictly increase and every bounded head is finite.")),
                    Paragraph(Text(
                        "The two weight ranges are disjoint. Indeed, write M=N+1. "
                        + "An equality between their normalized weights would give "
                        + "(M-1)^i*N^(j+1)=(N-1)^j*M^(i+1). "
                        + "If N is odd the left side is odd and the right side even; "
                        + "if N is even the left side is even and the right side odd. "
                        + "Hence one entire squared-ordinate sequence avoids the "
                        + "prescribed real target b. No positivity assumption on b is required.")),
                    Paragraph(Text(
                        "For each K>0 choose the first j with s(j)>K. All preceding "
                        + "terms of g(K) vanish and all subsequent terms form a geometric tail. "
                        + "Its exact sum is 2*D*a(j), strictly below 2*D/(K+1/4). "
                        + "The bound D<=N+1 gives the displayed strict inequality, including "
                        + "the case D=N+1. The proof establishes summability before evaluating "
                        + "the real infinite sum. A physical ordinate cutoff k>0 corresponds "
                        + "to K=k^2, yielding the bound 2*(N+1)/(k^2+1/4).")),
                    Paragraph(Text(
                        "This is an abstract support construction. It does not assert that "
                        + "the constructed points are zeros of zeta, or that they preserve "
                        + "additional exact head observations. No RH or simplicity assumption "
                        + "about actual zeta zeros enters the theorem."))),
                DescribeRole.Theorem))));
}
