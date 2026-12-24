using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer;

internal sealed class WitnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/QuantumRouting/jiangliuwang2026orientedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An unweighted oriented Cayley graph on a 13,824-element nonabelian group has 30 ordered perfect state transfers among six vertices.",
        H("Six transfer vertices in a connected nonabelian oriented Cayley graph"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("concrete-six-vertex-witness"),
                DeclarationHandle.Create(Prefix + "six_vertex_transfer"),
                H("The six-element transfer orbit"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("U"), Open, Tau, Close, Eq, F.Id("M"), Underscore, Grp(F.Id("g")), Comma, Sp,
                    Tau, Eq, Frac, Grp(Pi), Grp(D(6), Sqrt, Grp(D(3)))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the quaternion quotient Q and the additive factor D, written multiplicatively " +
                        "in G = Q × Multiplicative(D). Take C to be the union of the 27 quaternion and 32 abelian " +
                        "connections embedded along the two axes. The group G is nonabelian, has 13,824 vertices, " +
                        "and C has 59 connections. The connections are inverse-disjoint and the undirected " +
                        "support is connected.")),
                    Paragraph(Text("Let A be the paper’s skew adjacency of this graph and put U(t) = exp(tA). " +
                        "For every x,h ∈ G, A_(x,xh) = 1 if and only if h ∈ C. The element g = (z,(0,b)) has " +
                        "order six, and U(τ) is the row shift M_g with its unit at (x,xg). " +
                        "The orbit W = {g⁰,…,g⁵} equals the subgroup of integer powers of g. " +
                        "It has six vertices and 30 ordered distinct pairs.")),
                    Paragraph(Text("For every ordered distinct pair u,v ∈ W, some natural n with 0 < n < 6 has " +
                        "nτ > 0, |U(nτ)_(v,u)| = 1 and U(nτ)e_u = e_v, giving phase +1.")),
                    Paragraph(Text("The quaternion finite-set sum equals the row-regular " +
                        "group-ring matrix by injectivity. In the additive factor, multiplication by a connection is " +
                        "addition by that same connection, and taking its inverse is negation. This identifies the " +
                        "finite-set signed sum with the paper’s adjacency by transposition and injectivity.")),
                    Paragraph(Text("The row shift sends the column at x to xg⁻¹, giving all the transfers by the product theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("jiang-liu-wang-section-seven-two"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Affirmative answer to Jiang–Liu–Wang §7(ii)"),
                StatementSource.FromAuthor(SourceClaim()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("There exists a finite nonabelian group G with a connection set C disjoint from " +
                        "its inverse and a vertex subset W of size greater than four. Let A be the actual real " +
                        "skew adjacency of the arcs x → xh for h ∈ C, with +1 at (x,xh), −1 on the reverse " +
                        "and zero elsewhere. For every ordered distinct pair u,v ∈ W there is a real t > 0 " +
                        "with exp(tA)e_u = ±e_v, using the basis columns of equations (1.2) and (1.3).")),
                    Paragraph(Text("The exact question appears in arXiv:2612.14991v1, §7(ii), Transfer subsets of larger size. " +
                        "The concrete witness uses six powers of g and supplies phase +1 for each ordered pair."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("jiang-liu-wang-2026-nonabelian-cayley-six-transfer"),
                    ResolutionKind.Proved))),
        []));

    private static Formula SourceClaim() => new Formula.Aligned([
        Seq(Amp, Exists, Sp, F.Id("G"), Sp, F.Text, Grp(F.Id("finite"), Sp, F.Id("nonabelian"), Sp, F.Id("group")),
            Comma, Sp, F.Id("C"), Sp, Subseteq, Sp, F.Id("G"), Comma, Sp,
            F.Id("W"), Sp, Subseteq, Sp, F.Id("G"), Comma, Sp, F.Id("A"), Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("G"), Sp, Times, Sp, F.Id("G")), Colon),
        Seq(Amp, Quad, Open, Operatorname, Grp(F.Id("Disjoint")), Open,
            F.Id("C"), Comma, F.Id("C"), Caret, Grp(Minus, D(1)), Close, Sp,
            Land, Sp, Bar, F.Id("W"), Bar, Gt, D(4)),
        Seq(Amp, Quad, Quad, Land, Sp, Open, Forall, Sp, F.Id("x"), Comma, F.Id("y"), Sp, InMacro, Sp,
            F.Id("G"), Comma, Sp, F.Id("A"), Underscore, Grp(F.Id("x"), Comma, F.Id("y")), Eq,
            Indicator("x", "y"), Minus, Indicator("y", "x"), Close),
        Seq(Amp, Quad, Quad, Land, Sp, Open, Forall, Sp, F.Id("u"), Comma, F.Id("v"), Sp, InMacro, Sp,
            F.Id("W"), Comma, Sp, F.Id("u"), Neq, Sp, F.Id("v"), Sp, Rightarrow, Sp,
            Open, Exists, Sp, F.Id("t"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp,
            Open, F.Id("t"), Gt, D(0), Sp, Land, Sp,
            Exp, Open, F.Id("t"), F.Id("A"), Close, F.Id("e"), Underscore, Grp(F.Id("u")), Eq,
            Pm, Sp, F.Id("e"), Underscore, Grp(F.Id("v")), Close, Close, Close, Close)
    ]);

    private static Formula Indicator(string from, string to) => Seq(
        Mathbf, Grp(D(1)), Underscore, Grp(F.Id("C")),
        Open, F.Id(from), Caret, Grp(Minus, D(1)), F.Id(to), Close);
}
