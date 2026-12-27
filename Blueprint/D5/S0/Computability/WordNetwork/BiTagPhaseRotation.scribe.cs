using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagPhaseRotationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagPhaseRotation";

    private static DocumentBlock Result(string id, string name, string title, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{name}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordinary and extended letters rotate through their corresponding production rows.",
        H("Rotation of synchronized letters"),
        Blocks(
            Result("synchronized-rotation", "synchronized_rotation",
                "Rotate the first letter of any admitted synchronized prefix",
                "The ordinary encoding selects a row in the near letter section. The extended "
                + "encoding crosses the nonempty action section to select the corresponding far "
                + "row. Both rows write the same ordinary letter at the right edge. The even "
                + "runs restore the production text, and the odd run brings the head back to "
                + "the data boundary with the new even spacer."),
            Result("intercalate-rev", "intercalate_rev", "Reverse intercalated production rows",
                "Reversing the intercalated word reverses the gap and each row as well as the order of the rows."),
            Result("dividers-join", "dividers_join", "Compose two divided production sections",
                "Dividing the first list of rows over the divided second list is dividing their concatenation over the original suffix."),
            Result("dividers-append-suffix", "dividers_append_suffix", "Append a suffix to divided rows",
                "Appending a suffix to the divided rows gives the same word as supplying it to the divider encoding."),
            Result("even-divider-append", "append", "Concatenate even divider text",
                "Concatenating the two lists of green-run lengths gives the even-divider encoding of the joined text."),
            Result("intercalate", "intercalate", "Intercalate even divider text",
                "If the gap and each row admit the even green-run representation, the intercalated text admits that representation."),
            Result("reverse-action-even", "reverse_action_even", "Encode a reversed action rule by even runs",
                "The reversed action rule admits the even green-run representation in both the one-letter and two-letter cases."),
            Result("reverse-letter-even", "reverse_letter_even", "Encode a reversed letter rule by even runs",
                "The reversed letter rule admits the even green-run representation for every letter."),
            Result("even-dividers-count", "even_dividers_count", "Count separators in rows of even green runs",
                "There is one separator per even green run, in addition to those in the suffix."))));
}
