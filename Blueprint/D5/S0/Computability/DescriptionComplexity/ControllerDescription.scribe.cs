using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.DescriptionComplexity;

internal sealed class ControllerDescriptionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/DescriptionComplexity/ControllerDescription";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact binary description budget for independent choices in a controller table.",
        H("Descriptions of independently specified controller tables"),
        Blocks(
            Paragraph(Text(
                "Fix an ordered dictionary of input keys and an ordered dictionary of distinguishable "
                + "legal outputs. Each key may choose any output independently. The full family is "
                + "the functions from keys to outputs. If two keys are constrained to carry the same "
                + "output, the product count must be recomputed for the resulting subfamily.")),
            Describe.Lean(
                DescribeId.Create("prefix-description-capacity"),
                DeclarationHandle.Create($"{Module}.prefix_description_capacity"),
                H("An exact budget for a family of table descriptions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For all key counts n, choice counts r and budgets L, a deterministic description "
                        + "of every table exists exactly when r to the power n is at most two to the "
                        + "power L. Each table has a codeword of length at most L. The decoder recovers "
                        + "it, and the code for one table cannot be a prefix of the code for another.")),
                    Paragraph(Text(
                        "Pad each word with zeros to length L. If two padded words coincide, the "
                        + "originals are comparable as prefixes of the same word. Prefix freedom "
                        + "makes them describe the same table. This gives an injection into the L-bit words.")),
                    Paragraph(Text(
                        "For the converse, rank a table using its r-ary digits in key order, then "
                        + "write the rank in exactly L binary digits in little-endian order. The "
                        + "decoder checks the input length and rejects ranks outside the table "
                        + "family. At zero keys or one choice the family has one member and the "
                        + "semantic payload can be empty. With zero choices and a positive key count "
                        + "the family is empty."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The fixed dictionary and width are parameters of this prefix format. If they vary, "
                + "a version tag, prefix-coded sizes, unfrozen dictionary entries and the port "
                + "encoding must also be paid for. To describe a nonnegative integer x, write the "
                + "binary numeral for x plus one, preceded by one zero for each bit after its "
                + "leading one. The field is self-delimiting.")),
            Paragraph(Text(
                "A topologically ordered circuit stream can use a prefix-coded node count and one "
                + "three-bit tag for each of the six node kinds. A literal then costs twelve bits, "
                + "a fixed axis permutation three bits, and a unary or binary gate bears one or "
                + "two predecessor indices. With a common index width sufficient for the node "
                + "count, the exits carry two more indices. Thus for m nodes and index width w, "
                + "the node tags cost 3m bits, the index fields cost w bits times the number of "
                + "unary nodes plus twice the number of composition nodes plus two. The literal "
                + "and permutation fields add twelve and three bits per occurrence. A circuit "
                + "decoder rejects forward references and invalid output indices. Repeated references "
                + "encode fan-out without duplicating the referenced node. The encoding tag, port "
                + "conversions and a variable ROM also carry their own payloads. A bit lower bound "
                + "transfers to a gate lower bound only with an upper bound for the full executable "
                + "format.")))));
}
