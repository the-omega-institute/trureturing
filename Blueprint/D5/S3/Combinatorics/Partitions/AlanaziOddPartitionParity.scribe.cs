using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions;

internal sealed class AlanaziOddPartitionParityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Partitions/AlanaziOddPartitionParity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/alanazi2026inequalities");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At every odd weight above fifteen, the distinct lower-even family is larger.",
        H("Strict odd-weight parity bias in Convention (A)"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("convention-a-family"),
                DeclarationHandle.Create(Prefix + "PublishedFamily"),
                H("The two partition families"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For a natural weight n and lower parity zero or one, P(p,n) is the set "
                    + "of Mathlib partitions of n with no part equal to one. The parts of parity "
                    + "p are distinct and nonempty, and each is strictly smaller than every "
                    + "part of the opposite parity. The upper block is unrestricted in "
                    + "multiplicity and may be empty."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("strict-odd-convention-a-comparison"),
                DeclarationHandle.Create(Prefix + "published"),
                H("Conjecture 10.1 at odd weight"),
                StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "At weight twice m plus one, fixed-block gap bijections give the "
                    + "coefficients of the two counts. Pairing consecutive lengths yields "
                    + "nonnegative groups after the first. Each group absorbs its pure-odd "
                    + "boundary deficit by a surplus from its even length. The second group "
                    + "gives strictness after the first group's contribution at m at least "
                    + "eight, with the third group supplying the extra unit at eleven."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alanazi-et-al-2026-odd-a-partition-parity"),
                    ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var n = F.Id("n");
        Formula Count(Formula parity) =>
            new Formula.Apply(F.Id("card"), [new Formula.Apply(F.Id("P"), [parity, n])]);
        return new Formula.Bind(
            FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), Seq(Mathbb, Grp(F.Id("N"))),
            new Formula.TypeArrow(new Formula.Apply(F.Id("Odd"), [n]),
                new Formula.TypeArrow(
                    new Formula.Relation(D(1, 5), FormulaRelationOperator.LessThan, n),
                    new Formula.Relation(Count(D(1)), FormulaRelationOperator.LessThan, Count(D(0))))));
    }
}
