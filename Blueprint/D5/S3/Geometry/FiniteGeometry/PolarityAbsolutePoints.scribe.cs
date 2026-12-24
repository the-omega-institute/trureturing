using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class PolarityAbsolutePointsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Baer =
        LibraryNoteRef.Create("D5/L/Geometry/baer1946polarities");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A polarity of a projective plane of order n has n+1 absolute points when n is not a square, and s^2+1+2ks with 0 <= 2k <= s^2-s when n = s^2.",
        H("Absolute points of polarities of finite projective planes"),
        Blocks(Describe.Lean(
            DescribeId.Create("polarity-absolute-point-count"),
            DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/PolarityAbsolutePoints.absolute_point_count"),
            H("The number of absolute points"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromLiterature(Baer),
            Blocks(
                Paragraph(Text("Let phi assign a line to every point so that p lies on phi(q) only if q lies on phi(p). A point is absolute when it lies on its own line. The theorem lists the possible numbers of absolute points in terms of the order n of the plane. In particular there are at least n+1 of them and at most n*sqrt(n)+1, and their number is 1 modulo every prime divisor of n.")),
                Paragraph(Text("Symmetry alone makes phi injective. If phi(p)=phi(q) with p and q distinct, every point r of that line has phi(r) equal to the line m joining p and q. For any point x, the line phi(x) meets phi(p) in some r, so x lies on phi(r)=m, and m would contain every point. A plane with finitely many points has finitely many lines, so phi is a bijection.")),
                Paragraph(Text("Let A be the matrix with entry 1 at (p,q) when p lies on phi(q) and 0 otherwise, and let J be the all-one matrix. Two distinct lines meet in one point and every line has n+1 points, so A*A = n*I+J, while A*J = J*A = (n+1)*J. With s a square root of n, adding a suitable multiple of J to A gives a matrix B with B*B = n*I. Then (I+B/s)/2 is idempotent, its trace is its rank, and the trace of A equals n+1+2ks for an integer k. The trace of A is the number a of absolute points. If n is not a square then s is irrational, which forces k=0.")),
                Paragraph(Text("For n=s^2 it remains to bound k. The number a is not zero, since otherwise s would divide 1. On a line phi(z) that is not absolute, sending p to the common point of phi(p) and phi(z) is an involution whose fixed points are the absolute points on the line, so the number of these has the parity of n+1. An absolute line carries only one absolute point. For even n every line therefore carries an absolute point, and counting along the n+1 lines through a point that is not absolute gives a >= n+1. For odd n the n further lines through an absolute point each carry a second one, which again gives a >= n+1. Hence k >= 0.")),
                Paragraph(Text("For the upper bound, let x(z) be the number of absolute points on phi(z). Over the n^2+n+1-a lines that are not absolute, the sum of x is a*n and the sum of its squares is a*(a+n-1). The Cauchy--Schwarz inequality gives (a-1)^2 <= n^3, that is 2k+s <= s^2.")),
                Paragraph(Text("The hypotheses are needed. Every finite projective plane has a bijection from its points to its lines with no point on its own line, so symmetry cannot be dropped. For the triangle, whose three lines have two points each, sending a vertex to the opposite side is symmetric without absolute points, so the defining configuration of a projective plane cannot be dropped. The real projective plane with orthogonality has a symmetric map without absolute points, so finiteness cannot be dropped. These three examples are checked in the Lean source."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Statement()
    {
        Formula pp = F.Id("P"), ll = F.Id("L"), p = F.Id("p"), q = F.Id("q"), s = F.Id("s"), k = F.Id("k");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula order = Call("order", pp, ll);
        Formula square = Seq(s, Caret, D(2));
        Formula Phi(Formula x) => Seq(Varphi, Open, x, Close);
        Formula count = Call("card", Seq(OpenBrace, p, Colon, pp, Mid, Sp, p, InMacro, Sp, Phi(p), CloseBrace));
        return Seq(Begin, Grp(F.Id("aligned")),
            Amp, Forall, Sp, Open, pp, Sp, ll, Colon, F.Id("Type"), Close, Sp,
            OpenBracket, Call("Membership", pp, ll), CloseBracket, Sp,
            OpenBracket, Call("ProjectivePlane", pp, ll), CloseBracket, Sp,
            OpenBracket, Call("Finite", pp), CloseBracket, Sp,
            Open, Varphi, Colon, pp, To, Sp, ll, Close, Comma, RowBreak,
            Amp, Open, Forall, Sp, p, Sp, q, Colon, pp, Comma, Sp, p, InMacro, Sp, Phi(q), Implies, Sp,
            q, InMacro, Sp, Phi(p), Close, Implies, RowBreak,
            Amp, Open, Neg, Sp, Call("IsSquare", order), Implies, Sp, count, Eq, order, Plus, D(1), Close, Sp, Land, RowBreak,
            Amp, Forall, Sp, s, Colon, nat, Comma, Sp, order, Eq, square, Implies, Sp,
            Exists, Sp, k, Colon, nat, Comma, RowBreak,
            Amp, Quad, Sp, count, Eq, square, Plus, D(1), Plus, D(2), k, s, Sp, Land, Sp,
            D(2), k, Plus, s, Leq, Sp, square,
            End, Grp(F.Id("aligned")));
    }
}
