using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherSideCardinalityTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherSideCardinalityTransfer.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/archer2024pattern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting binary words gives the circular 1432 enumeration for every positive size and decreasing pattern length.",
        H("The Exact Circular 1432 Count"),
        Blocks(
            Describe.Lean(DescribeId.Create("archer-circular-1432-wishpool-target"),
                DeclarationHandle.Create(Prefix + "wishpool_target"),
                H("Closed form for all positive sizes and pattern lengths"),
                StatementSource.FromAuthor(ClosedForm()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In the Section 4 enumeration question of Archer, Borsh, Bridges, Graves and Jeske, "
                        + "a(n, k) counts single-cycle permutations on n labels whose one-line notation has no "
                        + "strictly decreasing subsequence of length k and whose cycle word avoids 1432 from "
                        + "every starting label. An occurrence of 1432 has ranks 1, 4, 3, 2 at four increasing "
                        + "positions. Each qualifying permutation contributes once.")),
                    Paragraph(Text("Every subtraction is natural-number subtraction, truncated at zero. "
                        + "Floor signs give natural-number division by two. C(n, 3) is the binomial "
                        + "coefficient and is zero for n below three.")),
                    Paragraph(Text("After setting aside the increasing rooted word, the position and value encodings "
                        + "count the words whose successor permutations avoid decreasing triples when k = 3. "
                        + "For k = 4 both encodings identify failures with binary words that start with 0, end with 1, "
                        + "and have an internal run of length at least two. Inclusion-exclusion accounts for "
                        + "the shared words in each pair of classes."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("archer-circular-1432"), ResolutionKind.Proved))),
        []));

    private static Formula ClosedForm()
    {
        Formula n = F.Id("n");
        Formula k = F.Id("k");
        Formula nMinusTwo = Seq(n, Sp, Minus, Sp, D(2));
        Formula tripleCount = Seq(D(1), Sp, Plus, Sp,
            FloorHalf(Seq(new Formula.Power(Seq(Open, nMinusTwo, Close), D(2)), Sp, Plus, Sp, D(1))));
        Formula quadrupleCount = Seq(new Formula.Power(D(2), Seq(n, Sp, Minus, Sp, D(1))), Sp, Minus, Sp,
            FloorHalf(Seq(D(3), Open, nMinusTwo, Close, Sp, Plus, Sp, D(1))));
        Formula unrestricted = Seq(new Formula.Power(D(2), n), Sp, Plus, Sp, D(1), Sp, Minus, Sp,
            Open, D(2), n, Sp, Plus, Sp, new Formula.Apply(F.Id("C"), [n, D(3)]), Close);

        return Disp(Seq(
            Forall, Sp, n, Comma, Sp, k, Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
            D(1), Sp, Leq, Sp, n, Sp, Land, Sp, D(1), Sp, Leq, Sp, k, Sp, Implies, Sp,
            new Formula.Apply(F.Id("a"), [n, k]), Sp, Eq, Sp,
            Begin, Grp(F.Id("cases")),
            D(0), Amp, k, Sp, Eq, Sp, D(1), RowBreak,
            D(1), Amp, k, Sp, Eq, Sp, D(2), Sp, Land, Sp, n, Sp, Eq, Sp, D(1), RowBreak,
            D(0), Amp, k, Sp, Eq, Sp, D(2), Sp, Land, Sp, D(2), Sp, Leq, Sp, n, RowBreak,
            tripleCount, Amp, k, Sp, Eq, Sp, D(3), RowBreak,
            D(1), Amp, k, Sp, Eq, Sp, D(4), Sp, Land, Sp, n, Sp, Leq, Sp, D(2), RowBreak,
            quadrupleCount, Amp, k, Sp, Eq, Sp, D(4), Sp, Land, Sp, D(3), Sp, Leq, Sp, n, RowBreak,
            unrestricted, Amp, D(5), Sp, Leq, Sp, k,
            End, Grp(F.Id("cases"))));
    }

    private static Formula FloorHalf(Formula numerator) => new Formula.Floor(new Formula.Fraction(numerator, D(2)));
}
