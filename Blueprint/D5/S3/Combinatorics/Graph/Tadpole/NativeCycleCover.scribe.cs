using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tadpole;

internal sealed class NativeCycleCoverDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/alsinai2026detour");

    public DocumentDefinition Create()
    {
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var m = F.Id("m");
        var n = F.Id("n");
        var s = F.Id("S");
        var finsets = Call("Finset", Call("Vertex", m, n));
        var cyclePart = FinsetCall("toLeft", s);
        var hypotheses = Seq(D(3), Sp, Leq, Sp, m, Sp, Land, Sp, D(1), Sp, Leq, Sp, n, Sp, Land, Sp,
            Call("IsDDD", s), Sp, Land, Sp, FinsetCall("Nonempty", cyclePart));
        var statement = Seq(Forall, Sp, Parenthesized(Seq(m, Comma, Sp, n, Sp, Colon, Sp, nat)), Comma, Sp,
            Forall, Sp, Parenthesized(Seq(s, Sp, Colon, Sp, finsets)), Comma, Sp,
            Parenthesized(hypotheses), Sp, Implies, Sp, Call("AdmissibleCyclePart", cyclePart));

        return DocumentDefinition.Create(ScribeNode.Create(
            "The cycle parts of detour different-distance sets on tadpoles with a positive-length tail.",
            H("Admissible Cycle Parts of Tadpole Sets"),
            Blocks(
                Node("tadpole-admissible-cycle-part", "AdmissibleCyclePart", DescribeRole.Definition,
                    "AdmissibleCyclePart(C) holds for a singleton, a pair whose two values have opposite "
                    + "parity when m is even, or the residue class with label values congruent to a "
                    + "modulo q, where q > 1 is an odd divisor of m, Nat.div(m,q) ≥ 3 and 1 ≤ a < q."),
                Node("tadpole-admissible-part-nonempty", "nonempty", DescribeRole.Theorem,
                    "AdmissibleCyclePart.nonempty gives C.Nonempty for every AdmissibleCyclePart(C)."),
                Node("tadpole-admissible-part-proper", "ne_univ", DescribeRole.Theorem,
                    "AdmissibleCyclePart.ne_univ shows C ≠ Finset.univ for m ≥ 3 and AdmissibleCyclePart(C)."),
                Node("tadpole-admissible-part-midpoint", "midpointClosed", DescribeRole.Theorem,
                    "AdmissibleCyclePart.midpointClosed gives CycleMidpointClosed(C) when m ≥ 3 and "
                    + "AdmissibleCyclePart(C)."),
                Node("tadpole-admissible-part-depth", "injOn_cycleDepth", DescribeRole.Theorem,
                    "AdmissibleCyclePart.injOn_cycleDepth gives Set.InjOn cycleDepth on C coerced to a "
                    + "set when m ≥ 3 and AdmissibleCyclePart(C)."),
                Node("tadpole-attached-path", "attachedPath", DescribeRole.Definition,
                    "Given hm proving m ≥ 3, attachedPath(hm,n) is the disjoint sum of the singleton "
                    + "zero label in Fin m and Finset.univ in Fin n."),
                Node("tadpole-attached-path-ddd", "attachedPath_isDDD", DescribeRole.Theorem,
                    "If hm proves m ≥ 3, then IsDDD(attachedPath(hm,n)) for every n."),
                Node("tadpole-attached-path-card", "attachedPath_card", DescribeRole.Theorem,
                    "If hm proves m ≥ 3, then card(attachedPath(hm,n)) = n + 1."),
                Node("tadpole-tail-only-sets", "subset_attachedPath_of_toLeft_empty", DescribeRole.Theorem,
                    "If hm proves m ≥ 3 and a finset S in Vertex(m,n) has empty toLeft(S), then "
                    + "S ⊆ attachedPath(hm,n)."),
                Node("tadpole-attached-path-maximal", "attachedPath_maximal", DescribeRole.Theorem,
                    "Given hm proving m ≥ 3 and n ≥ 1, attachedPath(hm,n) satisfies Maximal IsDDD."),
                Describe.Lean(DescribeId.Create("admissible-cycle-part"),
                DeclarationHandle.Create(Owner + "admissibleCyclePart"),
                H("Admissibility of the nonempty cycle part"),
                StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "Let C be the nonempty cycle part toLeft(S) of a detour different-distance set. "
                        + "IsDDD.admissibleCyclePart gives AdmissibleCyclePart(C). "
                        + "Its admissible shapes are a singleton, an opposite-parity pair on an even cycle, "
                        + "or the full class of labels congruent to a modulo an odd divisor q of m, "
                        + "with q > 1, m/q ≥ 3, and 1 ≤ a < q. Midpoint closure gives the three branches. "
                        + "The tail and mixed observer conditions impose the two extra restrictions "
                        + "on the residue-class branch.")),
                    Paragraph(DefinitionDsl.Text(
                        "Modulus one would select the full cycle. The distinct labels 1 and m − 1 "
                        + "have the same detour distance from the attachment, so every tail observer "
                        + "ties them and must be selected. The resulting full vertex set violates "
                        + "properness.")),
                    Paragraph(DefinitionDsl.Text(
                        "If q > 1 and a = 0, the selected labels q and m − q likewise have equal "
                        + "attachment depth. In particular this forces the tail vertex of height 1 "
                        + "into S. The cycle observer at x = (q + 1)/2 ties label q with that tail "
                        + "vertex. Indeed the shorter arc from 0 to x has length x and the shorter "
                        + "arc from x to q has length x − 1, giving detour distances m − x + 1 to "
                        + "both selected vertices. Since 0 < x < q, this observer lies outside the "
                        + "zero class, contradicting closure under mixed ties."))),
                DescribeRole.Theorem))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula FinsetCall(string name, Formula argument) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id("Finset"), Dot, F.Id(name))), [argument]);

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static DocumentBlock Node(string id, string declaration, DescribeRole role, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(declaration),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(description))), role);
}
