using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanReciprocalReflectionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/NymanReciprocalReflection.";
    private static Formula A => F.Id("a");
    private static Formula B => F.Id("b");
    private static Formula L => F.Id("L");
    private static Formula C => F.Id("c");
    private static Formula Target => F.Id("h");
    private static Formula App(Formula f, Formula x) => Seq(f, Open, x, Close);
    private static Formula Rho(Formula x) => Seq(F.Id("rho"), Underscore, Grp(x));
    private static Formula W(Formula x) => Seq(F.Id("w"), Underscore, Grp(x));
    private static Formula Inner(Formula x, Formula y) => Seq(Langle, Sp, x, Comma, y, Rangle);
    private static Formula Norm(Formula x) => Seq(Vert, Sp, x, Vert);
    private static Formula Sq(Formula x) => Seq(x, Caret, Grp(D(2)));
    private static Formula Div(Formula x, Formula y) => Seq(Frac, Grp(x), Grp(y));
    private static Formula Original => App(F.Id("B"), C);
    private static Formula Reflected => App(F.Id("D"), C);
    private static Formula Admissible(Formula x) => Seq(D(1), Le, x, Land, Sp, x, Le, L);

    private static DocumentBlock Theorem(string name, string title, Formula statement, string text) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted reciprocal reflection on the actual Nyman half-line carrier.",
        H("Finite reciprocal reflection"), Blocks(
            Paragraph(Text("Work in complex L2 on the positive half-line with Lebesgue measure and inner product conjugate-linear in the first argument. The real-parameter Nyman column rho_a is the L2 class of fract(1/(a x)), for a at least one. The target chi is the indicator of (0,1). These are the existing half-line vectors; no restriction to the unit interval is made.")),
            Paragraph(Text("For real L and a satisfying 1 <= a <= L, define the weighted reciprocal column by")),
            Paragraph(Math(Disp(Seq(W(A), Eq,
                Div(Seq(Sqrt, Grp(L)), A), Rho(Div(L, A)))))),
            Paragraph(Text("Whenever a column is present its parameter conditions imply L >= 1, so the square root is positive. A finite family has N natural, real parameters a_i with 1 <= a_i <= L for every i in Fin N, and arbitrary complex coefficient vectors c. Define B(c) as the sum of c_i rho_(a_i), and D(c) as the sum of c_i w_(a_i). Their source and target spaces below are their actual linear ranges in the half-line carrier. Empty families and repeated parameters are permitted; no separate positivity assumption on L is needed for an empty family.")),
            Theorem("reciprocal_gram", "The full half-line Gram reflection",
                Seq(Forall, Sp, A, Comma, B, Comma, Sp,
                    Open, Admissible(A), Land, Sp, Admissible(B), Close, Implies,
                    Inner(W(A), W(B)), Eq, Inner(Rho(A), Rho(B))),
                "The substitution x=(a b/L)y turns the two unweighted reflected fractional parts into rho_b(y) and rho_a(y). The Jacobian is a b/L. Both representatives are real-valued, so their product can be interchanged. Multiplication by the two real weights cancels this Jacobian exactly. This is a direct scaling calculation and uses no hypothesis about zeta zeros."),
            Theorem("finite_reciprocal_isometry", "An isometry of the concrete finite ranges",
                Seq(Exists, Sp, F.Id("U"), Comma, Sp, Forall, Sp, C, Comma, Sp,
                    App(F.Id("U"), Original), Eq, Reflected),
                "For every admissible finite family there exists a complex-linear isometric equivalence U from the range of B onto the range of D, satisfying the displayed equality for every coefficient vector c. The range membership of B(c) is understood in U's argument. Expanding the squared synthesis norms and using the Gram identity proves equality of norms for every c. Thus B and D have the same coefficient kernel. The quotient by this common kernel identifies their ranges, and its induced map preserves the ambient norm. This also handles singular Gram matrices without choosing independent columns."),
            Theorem("fixed_target_error", "The correction when the target is kept fixed",
                Seq(Forall, Sp, Target, Comma, C, Comma, Sp,
                    Sq(Norm(Seq(Target, Minus, Reflected))), Eq,
                    Sq(Norm(Seq(Target, Minus, Original))), Plus,
                    D(2), App(Seq(Operatorname, Grp(F.Id("Re"))),
                        Inner(Target, Seq(Original, Minus, Reflected)))),
                "For every admissible finite family, every target h in the half-line carrier, and every complex coefficient vector, the two synthesis norms agree. Expanding both squared errors therefore leaves precisely the displayed real target-correlation difference. Taking h=chi gives the original Nyman target. The formula keeps the same h on both sides; it does not assert that this correction vanishes."),
            Paragraph(Text("The isometry identifies the finite source geometries. Applying it to a target requires the target to lie in its source range, or an independently justified extension with a specified target image. In particular, this finite construction does not identify a global sine target, prove a target-coverage estimate, or identify the packet with an arithmetic representation in a second-moment spanning theorem. No asymptotic approximation rate or Riemann hypothesis is asserted."))
        ), [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Observer/Hilbert/NymanHalflineMellinKernel"))
        ]));
}
