using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Routing;

internal sealed class GroupValuedQueryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Routing/GroupValuedQuery";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula e = F.Id("e");
        Formula i = F.Id("i");
        Formula n = F.Id("n");
        Formula r = F.Id("r");
        Formula s = F.Id("s");
        Formula w = F.Id("w");
        Formula z = F.Id("z");
        Formula table = F.Id("D");
        Formula psi = F.Id("psi");
        Formula on = C("clean", D(1));
        Formula off = C("clean", D(0));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Reversible binary routing and clean-workspace memory queries with register values in an arbitrary group.",
            H("Reversible routing with group-valued registers"),
            Blocks(
                Paragraph(Text("An address is a word of n bits. The workspace is a set of wires, one for every leaf of the binary tree of depth n, and the network route(a, w) acts on every state w of the workspace by controlled negations. The workspace clean(e) carries the enable bit e on its input wire and is clear elsewhere. The value of the wire at the leaf i is leaf(w, i).")),
                Paragraph(Text("A table D gives a register value D(a) to every address. Register values lie in a group, written additively, which need not be commutative. The amount read(w) is the sum of the entries D(i) over the leaves i that are set in w, in the order of the addresses.")),
                Paragraph(Text("A query acts on triples (a, w, r) of an address, a workspace and a register. It routes, adds the entries at the set leaves to the register one after the other, and routes back. The map unquery routes, subtracts the same entries in the opposite order, and routes back. The depth n, the group and the table are arbitrary.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on the reversible memory query states a related result over Mathlib for commutative groups, with a unitary matrix over the complex numbers for finite groups.")),
                Law("group-query-route-leaf", "route_reaches_addressed_leaf", "Routing reaches the addressed leaf alone",
                    All(Vars(a, e), And(Eq(C("leaf", C("route", a, C("clean", e)), a), e), All(i, If(Not(Eq(i, a)), Eq(C("leaf", C("route", a, C("clean", e)), i), D(0)))))),
                    "This is Omega.Computability.ReversibleRouting.route_clean_leaf."),
                Law("group-query-effect", "query_effect", "The effect of a query",
                    All(Vars(a, r), And(All(w, Eq(C("query", a, w, r), Tuple(a, w, Add(r, C("read", C("route", a, w)))))), Eq(C("query", a, on, r), Tuple(a, on, Add(r, C("D", a)))), Eq(C("query", a, off, r), Tuple(a, off, r)))),
                    "The first part holds for every state of the workspace. The other two concern a clean workspace with and without the enable bit.",
                    "This combines query_apply, query_clean and query_idle of Omega.Computability.ReversibleRouting."),
                Law("group-query-reversible", "query_reversible", "A query is a bijection with an explicit inverse",
                    All(s, And(Eq(C("unquery", C("query", s)), s), Eq(C("query", C("unquery", s)), s))),
                    "The variable s runs over all triples of an address, a workspace and a register.",
                    "This combines Omega.Computability.ReversibleRouting.unquery_query and Omega.Computability.ReversibleRouting.query_unquery."),
                Law("group-query-amplitudes", "amplitude_action", "The action on amplitudes",
                    All(psi, And(All(s, Eq(C("unact", C("act", psi), s), C("psi", s))), All(s, Eq(C("act", C("unact", psi), s), C("psi", s))), All(Vars(a, r), Eq(C("act", psi, a, on, r), C("psi", a, on, Minus(r, C("D", a))))), All(z, If(C("constantOff", psi, z), C("constantOff", C("act", psi), z))))),
                    "An amplitude function psi assigns a value in an arbitrary type to every triple. The function act(psi) takes s to psi(unquery(s)), and unact(psi) takes s to psi(query(s)). The statement constantOff(psi, z) says that psi has the value z at every triple whose workspace differs from clean(1).",
                    "For complex amplitudes and z = 0, an amplitude function supported on the clean workspace is therefore sent to another one, with the register shifted by the entry at each address. For a finite group act is the pullback along a bijection of a finite set, so it preserves the sum of the squared absolute values. This last remark is not part of the theorem.",
                    "This combines unqueryAmplitude_queryAmplitude, queryAmplitude_unqueryAmplitude, queryAmplitude_clean and queryAmplitude_support of Omega.Computability.ReversibleRouting."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Not(Formula body) => new Formula.Not(Paren(body));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Tuple(Formula first, params Formula[] rest) => Paren(Vars(first, rest));
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
