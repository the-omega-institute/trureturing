using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tadpole;

internal sealed class CycleClassificationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/alsinai2026detour");

    public DocumentDefinition Create()
    {
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var m = F.Id("m");
        var c = F.Id("C");
        var finsets = Call("Finset", Call("Fin", m));
        var nonempty = new Formula.Apply(Seq(Operatorname, Grp(F.Id("Finset"), Dot, F.Id("Nonempty"))), [c]);
        var statement = Seq(Forall, Sp, Parenthesized(Seq(m, Sp, Colon, Sp, nat)), Comma, Sp,
            Forall, Sp, Parenthesized(Seq(c, Sp, Colon, Sp, finsets)), Comma, Sp,
            Parenthesized(Seq(D(0), Sp, Lt, Sp, m, Sp, Land, Sp, nonempty)), Sp,
            Implies, Sp, Parenthesized(Seq(Call("CycleMidpointClosed", c), Sp, Iff, Sp,
                Call("CycleMidpointShape", c))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "The shapes of nonempty finite sets closed under cyclic midpoints.",
            H("Midpoint Closure on Tadpole Cycle Labels"),
            Blocks(
                Node("cycle-midpoint-closed", "CycleMidpointClosed", DescribeRole.Definition,
                    "For C a finset in Fin m, CycleMidpointClosed(C) requires every x in Fin m "
                    + "with x + x = u + v in Fin m to belong to C whenever u,v are distinct members of C."),
                Node("cycle-midpoint-shape", "CycleMidpointShape", DescribeRole.Definition,
                    "CycleMidpointShape(C) holds when C is a singleton, C is a pair with distinct val "
                    + "parities and m is even, or there are natural numbers a,q such that q is odd, "
                    + "q divides m, Nat.div(m,q) ≥ 3 and a < q, and each x in Fin m belongs to C "
                    + "exactly when x.val % q = a."),
                Node("ddd-cycle-midpoint-shape", "cycleMidpointShape", DescribeRole.Theorem,
                    "IsDDD.cycleMidpointShape applies to any m ≥ 3 and native IsDDD finset S with "
                    + "nonempty toLeft(S). Its conclusion is CycleMidpointShape(toLeft(S))."),
                Describe.Lean(DescribeId.Create("cycle-midpoint-classification"),
                DeclarationHandle.Create(Owner + "cycleMidpointClosed_iff_cycleMidpointShape"),
                H("Classification of midpoint-closed cycle sets"),
                StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "CycleMidpointClosed requires C to contain every label x satisfying "
                        + "2x ≡ u + v modulo m for distinct u and v in C. CycleMidpointShape allows "
                        + "a singleton, an opposite-parity pair when m is even, or an entire residue "
                        + "class a modulo an odd divisor q of m, with 0 ≤ a < q and m/q ≥ 3. "
                        + "The residue-class case includes modulus one and classes through label 0.")),
                    Paragraph(DefinitionDsl.Text(
                        "With at least two selections, ordinary midpoint closure on the ordered "
                        + "labels makes them an arithmetic progression with odd step. An even "
                        + "gap between the last label and the first label lifted by m would force "
                        + "a selected midpoint within that gap, so the wrap gap is odd as well. "
                        + "For a pair, the two odd gaps make m even and the labels have opposite parity. "
                        + "For at least three labels, the midpoint of the last label and the lifted "
                        + "second label must be the lifted first label. This makes the wrap gap equal "
                        + "to the common step, so the progression fills a residue class.")),
                    Paragraph(DefinitionDsl.Text(
                        "A singleton has no distinct pair, and an opposite-parity pair has no midpoint "
                        + "modulo an even m. For a residue class, reduce the midpoint congruence "
                        + "modulo q. Since q is odd, cancellation of 2 puts the midpoint in the same class."))),
                DescribeRole.Theorem))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static DocumentBlock Node(string id, string declaration, DescribeRole role, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(declaration),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(description))), role);
}
