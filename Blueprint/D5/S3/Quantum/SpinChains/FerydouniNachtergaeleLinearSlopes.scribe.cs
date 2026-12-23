using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.SpinChains;

internal sealed class FerydouniNachtergaeleLinearSlopesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SpinModels/ferydouninachtergaele2026temperleylieb");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Linear growth of both signed slopes", H("Linear growth of both signed slopes"),
        Blocks(
            Describe.Lean(DescribeId.Create("ferydouni-nachtergaele-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("The source slope claim"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(FormulaDsl.Id("claim"),
                    FormulaLogicOperator.Iff, Seq(Open, ClaimBody(), Close)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For each open chain of length L ≥ 2, base-three indices encode magnetic words in the order −1, 0, 1. "
                    + "The local term is the singlet projection minus the real perturbation parameter times the total-spin-one projection. "
                    + "Let D be the kernel dimension at parameter zero. The tracked spacing uses increasing eigenvalues counted with multiplicity at zero-based indices D−1 and D. "
                    + "The predicates and slopes below are defined by the two one-sided limits of the difference quotient in Eq. (6.10). "
                    + "The ratios coerce L to a real number."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ferydouni-nachtergaele-result"),
                DeclarationHandle.Create(Prefix + "result"), H("The common slope density"),
                StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Termwise reindexing of bond matrix columns gives conjugate linear operators. "
                        + "The conjugacy preserves the kernel dimension and characteristic polynomial. "
                        + "Sorting the roots with multiplicity and reversing the order gives the same increasing eigenvalue list.")),
                    Paragraph(Text(
                        "Joining ground states yields a triplet density by subadditivity. "
                        + "The bilinear insertion defect gives a lower comparison for the maximal first-excited compression. "
                        + "The fixed-block upper comparison then gives the same limiting density. "
                        + "A polarized insertion bounds the minimum excited compression uniformly. "
                        + "These estimates give the common signed limits and prove the conjecture following Eq. (6.10)."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ferydouni-nachtergaele-2026-open-spin-one-linear-slopes"),
                    ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. args]);

    private static Formula Relation(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Limit(string slope, Formula value)
    {
        Formula l = FormulaDsl.Id("L");
        Formula quotient = Seq(Call(slope, l), Sp, Slash, Sp, l);
        Formula sequence = Seq(Open, FormulaDsl.Id("fun"), Sp, l, Sp, Mapsto, Sp, quotient, Close);
        return Call("Tendsto", sequence, FormulaDsl.Id("atTop"), Call("nhds", value));
    }

    private static Formula ClaimBody()
    {
        Formula l = FormulaDsl.Id("L"), a = FormulaDsl.Id("a");
        Formula d = Call("groundDimension", l);
        Formula finite = And(Relation(D(0), FormulaRelationOperator.LessThan, d),
            And(Relation(d, FormulaRelationOperator.LessThan, new Formula.Power(D(3), l)),
                Call("hasSourceSlopes", l)));
        Formula allLengths = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("L"),
            FormulaDsl.Id("Nat"), new Formula.Logic(Relation(D(2), FormulaRelationOperator.LessThanOrEqual, l),
                FormulaLogicOperator.Implies, finite));
        Formula range = And(
            Relation(Seq(D(1), Slash, D(2)), FormulaRelationOperator.LessThanOrEqual, a),
            And(Relation(a, FormulaRelationOperator.LessThanOrEqual, D(1)),
                And(Limit("muPlus", Seq(Minus, a)), Limit("muMinus", a))));
        Formula common = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("a"),
            FormulaDsl.Id("Real"), range);
        return And(Seq(Open, allLengths, Close), common);
    }
}
