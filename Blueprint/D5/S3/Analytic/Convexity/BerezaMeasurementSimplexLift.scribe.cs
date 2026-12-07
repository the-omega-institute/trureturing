using static StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Convexity;

internal sealed class BerezaMeasurementSimplexLiftDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/berezaslomczynskiszymusiak2026orthocentric");
    private static readonly LibraryNoteRef Antecedent =
        LibraryNoteRef.Create("D5/L/Convexity/heinekenmorillastarazaga2020balanced");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted orthocentric simplex lifts of nonminimal strictly s-tight measurements.",
        H("Orthocentric simplex lifts for nonminimal s-tight measurements"),
        Blocks(
            Paragraph(Text("Let H be a finite-dimensional real inner product space with its given "
                + "Euclidean structure. Fix the label set I = Fin(n), the state body S, and families "
                + "of vectors ψ in H and weights c in the reals indexed by I.")),
            Definition("DualStateBody", "The dual state body",
                Seq(Id("y"), InMacro, Op("DualStateBody", Id("S")), F.Iff,
                    For("x", Id("S"), Seq(Minus, D(1), Leq, Inner(Id("y"), Id("x"))))),
                "The lower bound follows the sign convention in Proposition 2."),
            Definition("Measurement", "A measurement on the fixed state body",
                Seq(Op("Measurement", Id("S"), Psi, Id("c")), F.Iff, MeasurementFormula()),
                "The body is compact and convex and contains zero in its interior. Proposition 2 "
                + "encodes each outcome by its dual-body vector and positive weight. Normalization "
                + "and weighted closure preserve the whole measurement."),
            Definition("StrictSTight", "Strict scalability",
                Seq(Op("StrictSTight", Psi), F.Iff, StrictFormula()),
                "Definitions 3 and 6 require strictly positive scaling factors for all labels "
                + "and a strictly positive tight-frame bound."),
            Supply("PositiveBarycentric", "Positive barycentric coordinates of zero",
                Seq(Op("PositiveBarycentric", Id("R"), Id("p")), F.Iff, BarycentricFormula()),
                "The positive coefficients sum to one and their affine combination is zero."),
            Supply("SignedGram", "The signed Gram matrix",
                Seq(Op("SignedGram", Id("R"), Id("p")), F.Iff, GramFormula()),
                "The off-diagonal entries are the common negative number −σ. The diagonal "
                + "entry at label i is σ(1/pᵢ−1)."),
            Supply("AltitudesAtZero", "Altitudes through zero",
                Seq(Op("AltitudesAtZero", Id("R")), F.Iff, AltitudeFormula()),
                "The direction from zero to each vertex is orthogonal to the direction space "
                + "of the opposite face."),
            Supply("AcuteAngles", "Acute edge angles",
                Seq(Op("AcuteAngles", Id("R")), F.Iff, AcuteFormula()),
                "At every vertex k the two edges to distinct other vertices make an angle "
                + "strictly between zero and π/2."),
            Supply("Coisometry", "The coisometry identity",
                Seq(Op("Coisometry", Id("Q")), F.Iff, For("x", Id("H"), Eq(Q(Adj(Id("Q"), Id("x"))), Id("x")))),
                "The displayed equality holds for every x in H. Equivalently QQ* is the identity."),
            Supply("SimplexLift", "The labelled simplex and its orthogonal projection",
                LiftFormula(),
                "The space E is a finite-dimensional real inner product space. Its labelled "
                + "vertices are affinely independent and span the full simplex in dimension n−1. "
                + "Zero is its interior orthocentre. The adjoint Q* identifies H isometrically "
                + "with its range in E. Under this identification Q is orthogonal projection, "
                + "with the image specified separately for every label."),
            Describe.Lean(DescribeId.Create("bereza-nonminimal-strict-stight-ic-iff-simplex-lift"),
                DeclarationHandle.Create(Prefix + "nonminimal_strictSTightIC_iff_simplexLift"),
                H("Strictly s-tight IC measurements are precisely the weighted simplex lifts"),
                StatementSource.FromAuthor(Disp(EndpointFormula())),
                AssessedProvenance.FromRepo(Source, Antecedent),
                Blocks(
                    Paragraph(Text("The question in §8.4(i) concerns n > dim H + 1. "
                        + "The equivalence keeps the state body, Euclidean structure and all cᵢ fixed. "
                        + "Spanning expresses informational completeness. Coincident and zero "
                        + "outcomes retain their labels.")),
                    Paragraph(Text("Normalize synthesis by sending eᵢ to sᵢψᵢ/√A. The tight "
                        + "frame equation makes this map T a coisometry. Normalize (cᵢ/sᵢ) to "
                        + "a positive unit vector u. Weighted closure gives Tu = 0, so T* lands "
                        + "in u⊥. Use pᵢ = uᵢ² and scale all eᵢ/uᵢ−u by "
                        + "√A times the norm of (cᵢ/sᵢ). Coordinate evaluation proves affine "
                        + "independence and weighted closure, and the Gram computation gives "
                        + "the signed matrix. The restriction of T gives the labelled images.")),
                    Paragraph(Text("For the converse, the altitude condition gives constant "
                        + "off-diagonal Gram entries as in Theorem 7(b). Positive barycentric "
                        + "closure gives their negative sign and determines the diagonal entries. "
                        + "The covariance Σᵢ pᵢRᵢRᵢ* takes each vertex Rⱼ to σRⱼ, so it is σI "
                        + "on their span E. Transport through Q and Q* yields the strict "
                        + "scalings cᵢ/√pᵢ.")),
                    Paragraph(Text("Theorem 4.10 of Heineken, Morillas and Tarazaga gives the "
                        + "regular simplex projection for balanced Parseval frames. Here the "
                        + "closure vector can be nonconstant, yielding the positive weighted "
                        + "orthocentric simplex and the exact prescribed measurement images."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("bereza-2026-nonminimal-stight-ic"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Definition(string name, string title, Formula formula, string prose) =>
        Entry(name, title, formula, prose, AssessedProvenance.FromLiterature(Source));
    private static DocumentBlock Supply(string name, string title, Formula formula, string prose) =>
        Entry(name, title, formula, prose, AssessedProvenance.FromRepo(Source));
    private static DocumentBlock Entry(string name, string title, Formula formula, string prose,
        AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("bereza-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula EndpointFormula() =>
        Seq(Paren(Premises(
                Op("Measurement", Id("S"), Psi, Id("c")),
                Eq(Op("span", Op("range", Psi)), Id("H")),
                Seq(Add(Op("dim", Id("H")), D(1)), Lt, Id("n")))),
            To,
            Paren(Seq(Op("StrictSTight", Psi), F.Iff, Op("Nonempty", Op("SimplexLift", Psi, Id("c"))))));

    private static Formula MeasurementFormula() =>
        Premises(Op("compact", Id("S")), Op("convex", Id("S")),
            Seq(D(0), InMacro, Op("int", Id("S"))),
            For("i", Id("I"), Seq(PsiAt("i"), InMacro, Op("DualStateBody", Id("S")))),
            For("i", Id("I"), Seq(D(0), Lt, At(Id("c"), "i"))),
            Eq(SumOver("i", At(Id("c"), "i")), D(1)),
            Eq(SumOver("i", Seq(At(Id("c"), "i"), PsiAt("i"))), D(0)));

    private static Formula StrictFormula() =>
        Seq(F.Exists, Sp, Id("s"), Comma, Id("A"), Comma,
            Premises(For("i", Id("I"), Seq(D(0), Lt, At(Id("s"), "i"))),
                Seq(D(0), Lt, Id("A")),
                For("x", Id("H"), Eq(SumOver("i",
                    Seq(Sup(At(Id("s"), "i"), D(2)), Inner(Id("x"), PsiAt("i")), PsiAt("i"))),
                    Seq(Id("A"), Id("x"))))));

    private static Formula BarycentricFormula() =>
        Premises(For("i", Id("I"), Seq(D(0), Lt, At(Id("p"), "i"))),
            Eq(SumOver("i", At(Id("p"), "i")), D(1)),
            Eq(SumOver("i", Seq(At(Id("p"), "i"), At(Id("R"), "i"))), D(0)));

    private static Formula GramFormula() =>
        Seq(F.Exists, Sp, SigmaLower, Comma, Premises(Seq(D(0), Lt, SigmaLower),
            For("i", Id("I"), For("j", Id("I"),
                Eq(Inner(At(Id("R"), "i"), At(Id("R"), "j")),
                    Seq(SigmaLower, Open,
                        Subtract(Seq(Frac, Grp(At(DeltaLower, "ij")), Grp(At(Id("p"), "i"))), D(1)),
                        Close))))));

    private static Formula AltitudeFormula() =>
        For("i", Id("I"),
            Seq(At(Id("R"), "i"), InMacro,
                Sup(Op("vectorSpan", Op("oppositeVertices", Id("R"), Id("i"))), Perp)));

    private static Formula AcuteFormula() =>
        Seq(F.Forall, Sp, Id("i"), Comma, Id("j"), Comma, Id("k"), InMacro, Sp, Id("I"), Comma,
            Premises(NotEqual(Id("i"), Id("j")), NotEqual(Id("i"), Id("k")),
                NotEqual(Id("j"), Id("k"))),
            To, Sp,
            Seq(D(0), Lt, Op("angle",
                Subtract(At(Id("R"), "i"), At(Id("R"), "k")),
                Subtract(At(Id("R"), "j"), At(Id("R"), "k"))),
                Lt, Seq(Frac, Grp(Pi), Grp(D(2)))));

    private static Formula LiftFormula() =>
        Seq(F.Exists, Sp, Id("E"), Comma, Id("R"), Comma, Id("p"), Comma, Id("Q"), Comma,
            Premises(
                Eq(Op("dim", Id("E")), Subtract(Op("card", Id("I")), D(1))),
                Op("AffineIndependent", Id("R")),
                Op("PositiveBarycentric", Id("R"), Id("p")),
                Seq(D(0), InMacro, Op("int", Op("conv", Op("range", Id("R"))))),
                Op("SignedGram", Id("R"), Id("p")),
                Op("AltitudesAtZero", Id("R")), Op("AcuteAngles", Id("R")),
                Op("Coisometry", Id("Q")), Op("Isometry", Sup(Id("Q"), Star)),
                Eq(Seq(Sup(Id("Q"), Star), Id("Q")),
                    Op("proj", Op("range", Sup(Id("Q"), Star)))),
                For("i", Id("I"), Eq(Q(At(Id("R"), "i")),
                    Seq(Frac, Grp(At(Id("c"), "i")), Grp(At(Id("p"), "i")), PsiAt("i"))))));

    private static Formula At(Formula v, string i) => Seq(v, Underscore, Grp(Id(i)));
    private static Formula Sup(Formula v, Formula k) => Seq(v, Caret, Grp(k));
    private static Formula PsiAt(string i) => At(Psi, i);
    private static Formula Inner(Formula x, Formula y) => Seq(Langle, Sp, x, Comma, y, Rangle);
    private static Formula SumOver(string i, Formula value) =>
        Seq(Sum, Underscore, Grp(Seq(Id(i), InMacro, Sp, Id("I"))), value);
    private static Formula For(string v, Formula s, Formula body) =>
        Seq(F.Forall, Sp, Id(v), InMacro, Sp, s, Comma, body);
    private static Formula Op(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(Id(name))), [.. args]);
    private static Formula Eq(Formula a, Formula b) => Equal(a, b);
    private static Formula Q(Formula x) => new Formula.Apply(Id("Q"), [x]);
    private static Formula Adj(Formula q, Formula x) => new Formula.Apply(Sup(q, Star), [x]);
    private static Formula Premises(params Formula[] parts) =>
        Seq(parts.Select(Paren).Aggregate((a, b) => Seq(a, Sp, Land, Sp, b)));
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula Id(string name) => F.Id(name);
}
