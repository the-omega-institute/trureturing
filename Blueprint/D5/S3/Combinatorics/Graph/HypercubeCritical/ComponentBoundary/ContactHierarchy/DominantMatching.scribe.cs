using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy;

internal sealed class DominantContactMatchingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dominant-coordinate contact matching",
        H("A hierarchy obstruction for all positive coordinate weights"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dominant-contact-matching"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/"
                    + "ContactHierarchy/DominantMatching.dominant_contact_matching"),
                H("The dominant contacts form a nonempty matching in every strict order"),
                StatementSource.FromAuthor(Disp(TheoremStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let V and A be finite sets of vertices and coordinate labels. Each vertex x has a nonempty set M(x) of missing coordinates. For each ordered vertex pair x,y there is a finite set C(x,y) of ordered contact labels (a,b), with a missing at x and b missing at y. There are no loops, and (a,b) belongs to C(x,y) exactly when (b,a) belongs to C(y,x). Distinct label pairs between the same vertices are allowed; a repeated identical label pair is represented once.")),
                    Paragraph(Text("For positive coordinate weights w, the diagonal entry D(w)[x,x] is the sum of w(a) squared over a in M(x). Its off-diagonal entry D(w)[x,y] is minus the sum of w(a)w(b) over (a,b) in C(x,y). Assume this actual weighted defect is positive semidefinite and singular for every strictly positive weight vector. In the display, Positive(w) means that every coordinate weight is positive, and PSD denotes positive semidefiniteness. In the switched Huang Gram setting, these are precisely the missing-coordinate diagonal and the contact products through singleton vertices. Gram factorization supplies positive semidefiniteness; universal saturation supplies singularity. The theorem uses these matrix hypotheses directly, independently of an eigenvector or its signs.")),
                    Paragraph(Text("Fix any injective natural-number ranking of the coordinate labels. Retain a contact exactly when its first label is maximal among the coordinates missing at its first endpoint and its second label is maximal among those missing at its second endpoint. Write H(rho,x,y) for adjacency in the resulting simple graph. This graph has an edge, and any two retained contacts sharing an endpoint have the same other endpoint. Because the ranking is injective, each endpoint has a unique maximal missing label, so at most one retained label pair occurs between a fixed pair of vertices. Thus the retained contacts themselves form a nonempty matching. No connectedness, positive kernel vector, or restriction to a particular cube dimension is assumed.")),
                    Paragraph(Text("Here is the weighted specialization and its limit. Choose the maximal missing coordinate m(x) at each vertex. Let B be the sum of all coordinate ranks and put r(a) = B minus rank(a). Set w(a) = u to the power r(a), for u positive. These weights are strictly positive. Divide the row and column indexed by x by u to the power r(m(x)). The normalized diagonal is the sum over a in M(x) of u to the power 2(r(a) minus r(m(x))). The normalized off-diagonal is minus the sum over contacts (a,b) of u raised to the sum of the two gaps r(a) minus r(m(x)) and r(b) minus r(m(y)). Every exponent is a nonnegative integer.")),
                    Paragraph(Text("These entries extend polynomially to u = 0. On the diagonal, only a = m(x) has exponent zero, giving one. Off the diagonal, exponent zero means both labels are maximal missing coordinates, so the entry is minus one for a retained contact and zero otherwise. Thus the limiting matrix is I minus the adjacency matrix of the retained graph. For u positive the original and normalized matrices are related by an invertible diagonal congruence. This preserves positive semidefiniteness and singularity. Continuity of each quadratic form and of the determinant gives the same properties at u = 0.")),
                    Paragraph(Text("If x and y are adjacent in the limiting graph, the quadratic form of I minus its adjacency matrix vanishes on the sum of their two coordinate vectors. Positive semidefiniteness places this vector in the kernel. A further neighbor z of x distinct from y would give at row z a value at most minus one, a contradiction. Every vertex therefore has at most one neighbor. If no edge existed, the limiting matrix would be the identity, with determinant one, contradicting singularity. The nonempty missing-coordinate assumption is necessary: an isolated vertex with no missing coordinate gives a zero diagonal block and can supply singularity without any contact.")),
                    Paragraph(Text("This is a necessary condition on universally saturated weighted contact blocks in Zhen-Mu Hong, Zi-Yi Wu and Zheng-Jiang Xia, Graph Sensitivity of Cartesian Products with Matched Bridges, arXiv:2610.09483v1, Section 7, Problem 2. The matching condition is necessary; its sufficiency and the value of f₂(Q₉) remain open. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
                DescribeRole.Theorem)),
        []));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula TheoremStatement()
    {
        var w = F.Id("w");
        var rho = Rho;
        var x = F.Id("x");
        var y = F.Id("y");
        var z = F.Id("z");
        var dw = Call("D", w);
        var universal = Seq(OpenBracket, Forall, Sp, w, Comma, Sp,
            Call("Positive", w), Sp, Implies, Sp, Open,
            Call("PSD", dw), Sp, Land, Sp, Call("det", dw), Sp, Eq, Sp, D(0),
            Close, CloseBracket);
        var nonempty = Seq(Open, Exists, Sp, x, Comma, Sp, y, Comma, Sp,
            Call("H", rho, x, y), Close);
        var unique = Seq(Open, Forall, Sp, x, Comma, Sp, y, Comma, Sp, z, Comma, Sp,
            Open, Call("H", rho, x, y), Sp, Land, Sp, Call("H", rho, x, z), Close,
            Sp, Implies, Sp, y, Sp, Eq, Sp, z, Close);
        return Seq(universal, Sp, Implies, Sp, Forall, Sp, rho, Comma, Sp,
            Call("Injective", rho), Sp, Implies, Sp,
            OpenBracket, nonempty, Sp, Land, Sp, unique, CloseBracket);
    }
}
