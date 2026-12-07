using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class KisrhombilleTypedCoordinationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/KisrhombilleTypedCoordination";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted symmetry of type-resolved shells and closed balls.",
        H("Type-resolved kisrhombille coordination"),
        Blocks(
            Paragraph(Text("In the triangular-lattice simplex-inclusion graph, tags 0, 1–3 and 4–5 "
                + "represent vertices, edges and faces, respectively. The class multiplicities at an "
                + "integer anchor are 1, 3 and 2. The representatives at the origin have tags 0, 1 and 4. "
                + "Adjacency includes direct vertex–face incidence.")),
            Statement("weighted-shell", "weighted_shell", "Weighted shell symmetry", Symmetry("shell"),
                "The shell counts simplices in a destination class at exactly distance n. "
                + "Translation and the lattice rotation (i,j) ↦ (−j,i+j) act transitively on each class. "
                + "Thus the first product counts anchored ordered pairs with source class c(s). "
                + "Reversing each pair and translating its new source to the origin sends "
                + "(t,u,z) to (u,t,−z) and exchanges the two classes."),
            Statement("weighted-ball", "weighted_ball", "Weighted closed-ball symmetry", Symmetry("ball"),
                "The closed ball uses distances at most n. The triangle inequality places the entire "
                + "ball in the union of face-root shells through radius d(F,s)+n, so the same reversal "
                + "counts finite sets. Both identities allow arbitrary roots, equal classes and radius zero."),
            Statement("initial-shells", "initial_shells", "The first two shell matrices", InitialShells(),
                "At radius zero the typed shell contains only the root when X = Y and is empty otherwise. "
                + "At radius one adjacency bounds both "
                + "anchor coordinates between −1 and 1. Checking support inclusion on that finite window "
                + "gives rows (0,6,6), (2,0,2) and (3,3,0) in vertex, edge and face order."),
            Paragraph(Text("The type-resolved statement is from formalization request #942. OEIS A298040 "
                + "revision 36, Crossrefs, identifies the three aggregate coordination sequences.")))));

    private static DocumentBlock Statement(string id, string name, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula Symmetry(string count)
    {
        var n = V("n");
        var s = V("s");
        var t = V("t");
        var x = Call("c", s);
        var y = Call("c", t);
        return All("n", Seq(Mathbb, Grp(V("N"))), All("s", V("Simplex"), All("t", V("Simplex"),
            Equal(Mul(Call("m", x), Call(count, s, n, y)), Mul(Call("m", y), Call(count, t, n, x))))));
    }

    private static Formula InitialShells()
    {
        var x = V("X");
        var y = V("Y");
        var r = Call("root", x);
        var classes = Call("Fin", D(3));
        return All("X", classes, All("Y", classes, Seq(
            Equal(Call("shell", r, D(0), y), new Formula.Subscript(D(1), Equal(x, y))),
            Sp, Land, Sp,
            Equal(Call("shell", r, D(1), y), Call("shellOneMatrix", x, y)))));
    }

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Equal(Formula a, Formula b) => Seq(a, Sp, F.Eq, Sp, b);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, V(name), Colon, Sp, type, Comma, Sp, body);
}
