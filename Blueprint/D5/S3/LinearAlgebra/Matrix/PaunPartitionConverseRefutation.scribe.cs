using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class PaunPartitionConverseRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/paun2026gplusmethod");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bracketed positivity of the product fails to guarantee compatible intermediate partitions.",
        H("Păun’s Partition Converse for Arbitrary Endpoints"),
        Blocks(
            Describe.Lean(DescribeId.Create("paun-general-endpoint-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("Necessity for Theorem 1.20"),
                StatementSource.FromAuthor(ClaimFormula()), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The row and column endpoint partitions are given. Each "
                    + "matrix is real, nonnegative and has a positive entry in each row. "
                    + "The factors have adjacent dimensions d(i) and d(i+1). A partition chain "
                    + "covers every index at every position, has the given endpoints and makes "
                    + "each factor bracketed-positive across its adjacent partitions."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("paun-general-endpoint-refuted"),
                DeclarationHandle.Create(Prefix + "result"), H("The general converse is false"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An entrywise positive product satisfies bracketed positivity "
                    + "between the one-block row partition and the singleton column partition. "
                    + "For any singleton output block, select the full row block and use entrywise "
                    + "positivity on its rows. Thus the general necessity would imply the "
                    + "fixed-endpoint necessity already refuted by the two stochastic factors."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("paun-2026-row-allowable-partition-converses"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        var t = F.Id("t");
        var d = F.Id("d");
        var i = F.Id("i");
        var m = F.Id("M");
        var r = F.Id("R");
        var c = F.Id("C");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var positions = Call("Fin", Add(t, Num(1)));
        var positiveDimensions = All("i", positions,
            new Formula.Relation(Num(0), FormulaRelationOperator.LessThan, At(d, i)));
        var allowable = All("i", Call("Fin", t), Call("RowAllowable", At(m, i)));
        var premise = Call("BracketedPositive", Call("product", d, m), r, c);
        var conclusion = Call("HasPartitionChain", m, r, c);
        var endpoints = All("R", Call("Partition", At(d, Num(0))),
            All("C", Call("Partition", At(d, t)), Implies(allowable, Implies(premise, conclusion))));
        var length = new Formula.Relation(Num(2), FormulaRelationOperator.LessThanOrEqual, t);
        return Disp(new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff,
            All("t", nat, Implies(length, All("d", Seq(positions, To, Sp, nat),
                Implies(positiveDimensions, All("M", Call("Factors", t, d), endpoints)))))));
    }

    private static Formula At(Formula f, Formula i) => Seq(f, Open, i, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create(name), type)], body);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
