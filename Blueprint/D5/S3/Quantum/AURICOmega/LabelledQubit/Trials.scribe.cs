using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class TrialsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arbitrarily late visits observable from the row history support arbitrarily late successful constant-word trials.",
        H("Constant-word trials at prefix-observable visits"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ae-constant-words-on-visits"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/Trials.ae_constant_words_on_visits"),
                H("Constant words occur at arbitrarily late visits"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix any prescribed previous row, a set of length-n prefixes for each natural n, a row selector on those " +
                        "prefixes, and a natural word length m, including zero. For almost every acting-row path, if its prefix is " +
                        "in the corresponding visit set at arbitrarily late n, then at arbitrarily late such n all m acting rows " +
                        "from coordinate n through n + m − 1 equal the row selected from that prefix. For m = 0 the word condition " +
                        "is vacuous.")),
                    Paragraph(Text("For positive m, the specified word has a uniform conditional probability lower bound (1/4)ᵐ. Using visits " +
                        "on a residue class modulo the word length gives disjoint trials, and conditional Borel–Cantelli transfers " +
                        "infinitely many visits to infinitely many successes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ae-limsup-radius-sq-eq-one-of-frequent-visits"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/Trials.ae_limsup_radiusSq_eq_one_of_frequent_visits"),
                H("Positive-band visits force upper squared radius one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a prescribed previous row, a physical initial population q and a real threshold δ > 0. For almost " +
                        "every acting-row path, if its squared radius is at least δ at arbitrarily late times, its squared radius " +
                        "has upper limit one.")),
                    Paragraph(Text("At a visit some coordinate is at least δ/3. It can be selected using the observed prefix, and the " +
                        "geometric deficit estimate gives a repetition length that works uniformly from that lower bound to any " +
                        "fixed target below one. Constant-word successes and physicality then give the upper limit."))),
                DescribeRole.Theorem))));
}
