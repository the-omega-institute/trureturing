using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic;

internal sealed class UnicyclicPolynomialDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Certificates/mukherjeeray2026connected");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A full-cycle term and a sum over proper arcs give every coefficient of the connected zero forcing polynomial.",
        H("Connected zero forcing on a unicyclic graph"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unicyclic-polynomial"), DeclarationHandle.Create(Owner + "unicyclicPolynomial"),
                H("The full cycle and the proper arcs"), StatementSource.FromAuthor(PolynomialFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For the supplied closed walk c, let m = length(c) - 3 using natural subtraction, and let N(c) = m + 3. This is the indexing length even when c is not a simple cycle. The vertex at index i in Fin(N(c)) is cycleVertex(c,i) = c.getVert(i.val). All index addition and subtraction are in Fin(N(c)), with natural offsets cast to that type. The proper arcs ProperArc(m) are the pairs p = (s,l) in Fin(N(c)) × Fin(N(c)) satisfying 2 ≤ l.val. The finite set vertices(p) consists of the indices i with (i-s).val < l.val.")),
                    Paragraph(Text("For such p, write d = N(c)-l.val and b = s+(l.val-1). The two selected endpoints, in gap order, are b and b+(d+1). The flag pair f consists of Boolean values f.1 and f.2 for these endpoints, respectively. A natural gap position j is blocked if j=0 and f.1 is true, or if j=d+1 and f.2 is true, or if j differs from both of these positions and cycleVertex(c,b+j) has a child in the relation of RootedEnumeration. GapTest(c,h,p,f) requires, for every pair of natural positions i,j with j≤d+1 and i+2≤j, that a block at i implies no block at j.")),
                    Paragraph(Text("OmittedPaths(c,h,vertices(p)) requires that for every index outside vertices(p), every descendant of its cycle vertex has at most one child, with the same reflexive transitive descendant relation as in RootedEnumeration. The inner sum is filtered by both OmittedPaths and GapTest. A failed test gives the zero polynomial.")),
                    Paragraph(Text("The factor arcFactor(c,h,p,f,i) is in the semiring of natural-coefficient polynomials in X. At an index outside vertices(p) it is 1. At an index inside vertices(p) it is computedRootState(c,h,cycleVertex(c,i),f.1) if i=b, computedRootState(c,h,cycleVertex(c,i),f.2) if i=b+(d+1) and i differs from b, and computedRoot(c,h,cycleVertex(c,i)) at every other selected index. Thus the product over all indices reproduces the selected-root product, with the omitted vertices contributing one. When c is a unique cycle, the first product enumerates full-cycle selections and the filtered sum enumerates proper-arc selections."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mukherjee-ray-unicyclic-all-degrees"), DeclarationHandle.Create(Owner + "result"),
                H("Every coefficient counts labelled connected forcing sets"),
                StatementSource.FromAuthor(ResultFormula()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any finite vertex carrier with decidable equality, take a connected simple graph and a simple cycle walk that traverses its unique undirected cycle exactly once, with any starting vertex on the cycle and either orientation. Uniqueness compares the undirected edge sets of simple cycles. In every natural degree k, the coefficient of the formula counts the actual subsets of size k whose induced subgraph is connected and whose ordinary unique-white-neighbor forces eventually color the entire graph.")),
                    Paragraph(Text("A disjoint fort rules out two separated blocked positions. When all blocked positions lie in a single vertex or two consecutive vertices, sweeps from the two selected endpoints color every cycle vertex. The remaining forces follow the attached trees. Restriction to these trees and disjoint union are inverse and preserve total size. Each forcing set has exactly one case, determined by its full cycle or proper arc and the two endpoint flags."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mukherjee-ray-2026-unicyclic-connected-zero-forcing-polynomial"),
                    ResolutionKind.Proved)))));

    private static Formula PolynomialFormula()
    {
        Formula c = F.Id("c"), h = F.Id("h"), i = F.Id("i"), p = F.Id("p"), f = F.Id("f");
        Formula indices = Call("Fin", Call("N", c));
        Formula arcParameter = Seq(Call("length", c), Sp, Minus, Sp, D(3));
        Formula flags = Seq(F.Id("Bool"), Sp, Times, Sp, F.Id("Bool"));
        Formula full = Seq(Bounded(Prod, "i", indices), Sp,
            Call("computedRoot", c, h, Call("cycleVertex", c, i)));
        Formula allowed = new Formula.Logic(Call("OmittedPaths", c, h, Call("vertices", p)),
            FormulaLogicOperator.And, Call("GapTest", c, h, p, f));
        Formula arcTerms = Seq(Bounded(Sum, "p", Call("ProperArc", arcParameter)), Sp,
            new Formula.Subscript(Sum, Seq(f, Sp, Colon, Sp, flags, Comma, Sp, allowed)), Sp,
            Bounded(Prod, "i", indices), Sp, Call("arcFactor", c, h, p, f, i));
        Formula body = new Formula.Relation(Call("unicyclicPolynomial", c, h),
            FormulaRelationOperator.Equal, new Formula.Binary(full, FormulaBinaryOperator.Add, arcTerms));
        return Disp(PolynomialBinders(body));
    }

    private static Formula ResultFormula()
    {
        Formula g = F.Id("G"), c = F.Id("c"), h = F.Id("h"), k = F.Id("k");
        Formula body = new Formula.Relation(
            Call("coeff", Call("unicyclicPolynomial", c, h), k),
            FormulaRelationOperator.Equal, Call("coefficient", g, k));
        body = All("k", Seq(Mathbb, Grp(F.Id("N"))), body);
        body = All("hc", Call("UniqueCycle", c), body);
        return Disp(PolynomialBinders(body));
    }

    private static Formula PolynomialBinders(Formula body)
    {
        Formula v = F.Id("V"), g = F.Id("G"), a = F.Id("a");
        body = All("c", Call("Walk", g, a, a), body);
        body = All("h", Call("Connected", g), body);
        body = Inst(Call("Fintype", v), Inst(Call("DecidableEq", v), body));
        body = All("a", v, body);
        body = All("G", Call("SimpleGraph", v), body);
        return All("V", Seq(F.Id("Type"), Sp, F.Id("u")), body);
    }

    private static Formula Bounded(Formula op, string name, Formula type) =>
        new Formula.Subscript(op, Seq(F.Id(name), Sp, Colon, Sp, type));

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, F.Id(name), Sp, Colon, Sp, type, Close, Comma, Sp, body);

    private static Formula Inst(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
