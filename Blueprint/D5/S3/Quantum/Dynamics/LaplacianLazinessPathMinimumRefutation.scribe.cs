using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class LaplacianLazinessPathMinimumRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/LaplacianLazinessPathMinimumRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/HilbertOperators/mohan2026laziness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sixteen-vertex Cartesian product has lower Laplacian laziness than the path.",
        H("The path minimum fails"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The proposed universal minimum"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Mohan, Tamon, Xu and Zhan ask in Section 8(ii) of arXiv:2608.20739v1, PDF page 46, "
                    + "whether the path minimizes the Laplacian average-mixing trace among all graphs of "
                    + "its order. SimpleGraph.pathGraph n is the consecutive-label path on Fin n. "
                    + "The reused laziness definition takes the trace of the sum of Hadamard squares of "
                    + "the full orthogonal eigenspace projectors for the real Laplacian D-A. "
                    + "The quantifier includes disconnected graphs."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("A strict counterexample at order sixteen"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Paren(F.Id("claim"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The witness is the Cartesian product of the complement of the eight-vertex "
                        + "path with the two-vertex complete graph. Label (i,a) by 2i+a. In each layer, "
                        + "base positions at distance at least two are adjacent. Between layers, "
                        + "only vertices with the same base position are adjacent.")),
                    Paragraph(Text(
                        "The integer certificate checks a degree-sixteen annihilator on each actual "
                        + "graph Laplacian, together with the polynomial identity for equal and "
                        + "unequal eigenvalue pairs and the diagonal moment contraction. "
                        + "It gives laziness 11/8 for the witness and 23/16 for the path, a strict "
                        + "gap of 1/16. The equality polynomial counts every pair of eigenbasis "
                        + "vectors in a repeated eigenspace.")),
                    Paragraph(Text(
                        "Godsil established the path mixing formula, also given by Coutinho and Godsil "
                        + "in Theorem 15.9.1 of Graph Spectra and Continuous Quantum Walks. "
                        + "Mohan et al. state the product, complement and path facts in Theorem 2.3, "
                        + "Lemma 2.5 and Theorems 2.8–2.9. GPT Pro proposed the complement-path product "
                        + "and the dyadic spectrum separation argument recorded in issue #13090. "
                        + "The Lean statement uses the fixed-order witness."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mohan-tamon-xu-zhan-laplacian-laziness-path-minimum"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);

    private static Formula Paren(Formula a) => Seq(Open, a, Close);

    private static Formula ClaimFormula()
    {
        Formula n = F.Id("n"), g = F.Id("G");
        Formula natural = Seq(Mathbb, Grp(F.Id("N")));
        Formula graph = Call("SimpleGraph", Call("Fin", n));
        Formula comparison = Le(Call("laziness", Call("pathGraph", n)), Call("laziness", g));
        Formula allGraphs = All("G", graph, Seq(OpenBracket,
            Call("DecidableRel", Call("Adj", g)), CloseBracket, Comma, Sp, comparison));
        Formula domain = new Formula.Logic(Paren(Le(new Formula.Number(1), n)),
            FormulaLogicOperator.Implies, Paren(allGraphs));
        return new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff,
            Paren(All("n", natural, domain)));
    }
}
