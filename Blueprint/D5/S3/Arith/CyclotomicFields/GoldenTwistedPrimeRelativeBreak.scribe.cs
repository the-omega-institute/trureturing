using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenTwistedPrimeRelativeBreakDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GoldenTwistedPrimeRelativeBreak", H("Twisted prime-relative break arithmetic"), Blocks(
            Describe.Lean(DescribeId.Create("block-constant-grade"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.block_constant_grade"),
                H("Unique constant-block grade"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the explicit coefficient valuation bounds, the constant slot uniquely attains its grade, directly using protected Eisenstein grade separation. The valuation bounds from local norm-block fields remain written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exceptional-first-increment"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.exceptional_first_increment"),
                H("Exceptional first inverse-Herbrand increment"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Specializing the protected relative radical jump formula yields the exact rational increment 2p minus 1. This is the finite arithmetic of the inverse-Herbrand piece, not a local-field ramification formalization."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("absolute-break-forces-first-contact"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.absolute_break_forces_first_contact"),
                H("First contact forced by the supplied absolute-break conditions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given the explicit first inverse-Herbrand pieces, a break at most p and not p minus 1, and the contact lower bound p to the r, the arithmetic forces r equal to one, initial break p and relative distance 2p. The identification of these hypotheses with an actual conditional golden field, the normal closure, absolute Galois group and its filtration remain written. No converse or actual exceptional-prime occurrence is claimed."))), DescribeRole.Theorem))));
}
