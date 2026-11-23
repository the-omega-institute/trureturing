using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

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
                H("The full cycle and the proper arcs"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the order of the vertices along the supplied simple cycle. The full-cycle term is the product of the total rooted polynomials over the cycle vertices. For each distinct proper cycle arc of length at least two, sum over the two omission flags at each of its endpoints. A selected interior root contributes its total polynomial. A selected endpoint contributes the state specified by its flag.")),
                    Paragraph(Text("Each omitted cycle vertex must have a rooted path and contributes a factor of one. In the linear gap, including both selected endpoints, an interior position is blocked when its omitted root has a child. An endpoint is blocked when its flag specifies an omitted child. A term is allowed when no two blocked positions have distance at least two in this linear order. A failing path or gap test contributes zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mukherjee-ray-unicyclic-all-degrees"), DeclarationHandle.Create(Owner + "result"),
                H("Every coefficient counts labelled connected forcing sets"),
                StatementSource.FromAuthor(ResultFormula()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any finite vertex carrier with decidable equality, take a connected simple graph and any closed walk representing its unique undirected simple cycle. In every natural degree k, the coefficient of the formula counts the actual subsets of size k whose induced subgraph is connected and whose ordinary unique-white-neighbor forces eventually color the entire graph.")),
                    Paragraph(Text("A disjoint fort rules out two separated blocked positions. When all blocked positions lie in a single vertex or two consecutive vertices, sweeps from the two selected endpoints color every cycle vertex. The remaining forces follow the attached trees. Restriction to these trees and disjoint union are inverse and preserve total size. Each forcing set has exactly one case, determined by its full cycle or proper arc and the two endpoint flags."))),
                DescribeRole.Theorem))));

    private static Formula ResultFormula()
    {
        Formula v = Id("V"), g = Id("G"), a = Id("a"), c = Id("c"), h = Id("h"), k = Id("k");
        Formula body = new Formula.Relation(
            Call("coeff", Call("unicyclicPolynomial", c, h), k),
            FormulaRelationOperator.Equal, Call("coefficient", g, k));
        body = All("k", Seq(Mathbb, Grp(Id("N"))), body);
        body = All("hc", Call("UniqueCycle", c), body);
        body = All("c", Call("Walk", g, a, a), body);
        body = All("h", Call("Connected", g), body);
        body = All("a", v, body);
        body = All("G", Call("SimpleGraph", v), body);
        body = Inst(Call("Fintype", v), Inst(Call("DecidableEq", v), body));
        return Disp(All("V", Seq(Id("Type"), Sp, Id("u")), body));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, Id(name), Sp, Colon, Sp, type, Close, Comma, Sp, body);

    private static Formula Inst(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(Id(name))), [.. args]);
}
