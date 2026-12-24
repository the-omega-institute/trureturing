using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.MeasureTheory;

internal sealed class InoueModularCollapseRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/inoue2026haartype");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A regular Borel measure on the discrete integers scales by one half under translation by one.",
        H("Inoué’s Modular Collapse Conjecture"),
        Blocks(
            Describe.Lean(DescribeId.Create("modular-collapse-claim"),
                DeclarationHandle.Create(Module + ".claim"), H("The left modular collapse claim"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For every locally compact Hausdorff topological quasigroup satisfying "
                    + "((xy)z)y = x(y(zy)), take any regular Borel measure and any positive real "
                    + "function j that scales it under left-translation pushforward. Conjecture 1 "
                    + "asserts j(a) = 1 for every a. The closed Lean proposition quantifies over "
                    + "carriers in Type, which includes the integer counterexample."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("modular-collapse-refutation"),
                DeclarationHandle.Create(Module + ".result"), H("Weighted counting measure on the integers"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Inoué’s §9 computes the right translation of left Haar measure on the affine "
                        + "group. Pushing that measure forward by inversion gives a counterexample with "
                        + "left scalar 1/2 at (2, 0) and right scalar one everywhere.")),
                    Paragraph(Text(
                        "Addition on the discrete integers is associative, and subtraction gives both "
                        + "continuous divisions. Give each integer n mass 2ⁿ. Finite singleton masses "
                        + "give local finiteness, and the measure is regular on this countable discrete space. "
                        + "Its mass at zero is one.")),
                    Paragraph(Text(
                        "The preimage of {b} under right translation by a is {b − a}. Since "
                        + "2^(b−a) = 2^(−a) · 2^b, countable measure extensionality gives the right "
                        + "pushforward law. Commutativity gives the left law with the same scalar. "
                        + "At a = 1 the left scalar is 1/2, contradicting the claimed value of one."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("inoue-2026-modular-collapse-conjecture"),
                    ResolutionKind.Refuted)))));
}
