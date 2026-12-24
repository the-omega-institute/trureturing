using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms;

internal sealed class ControlledTableFibersDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Classify the labeled transition tables compatible with a complete family of bounded controlled observations.",
        H("Fibers of Labeled Controlled Transition Tables"),
        Blocks(
            Paragraph(Text("The state, action and readout types are arbitrary. A table chooses a successor for each action and each labeled state. The readout is common to the original table T and each candidate V. The observations assign an output to every word of length at most the horizon from each individual starting state, including every prefix.")),
            Entry("controlled-table-compatible", "Compatible", "Compatible tables",
                "For every labeled start and every word of length at most the horizon, running the word under the candidate and original tables yields the same final readout."),
            Theorem("controlled-table-signature", "compatible_iff_signature", "Exact signature criterion",
                "The candidate agrees through horizon d+1 if and only if for every action and starting state, the candidate successor and true successor have the same depth-d controlled signature computed under the true table.",
                "From agreement, use a word beginning with the given action and compare its tail with the same tail run from the labeled candidate successor. This makes both tails comparable under the true table. Conversely, induct on the word, first comparing candidate and true tails from the candidate successor, then using the depth-d signature criterion to move to the true successor. The labeled-start quantifier is used in both directions."),
            Entry("controlled-table-class-fiber", "ClassFiber", "A true signature class",
                "The states projecting to the given class in the existing depth-d signature quotient."),
            Entry("controlled-table-all", "Tables", "All compatible update tables",
                "The subtype of deterministic tables agreeing with the true table through horizon d+1."),
            Equivalence("controlled-table-product", "tableEquiv", "Independent successor choices",
                "The compatible tables are equivalent to independent choices from the eligible class for each pair of action and labeled start.",
                "Rewrite compatibility as preservation of the successor's quotient projection, then split the subtype condition over the dependent product."),
            Theorem("controlled-table-card", "card_tables", "Number of compatible tables",
                "For finite action and state types, the count is the product over every action and starting state of the size of its true successor's depth-d signature class.",
                "Take the cardinality of the dependent product of successor-class choices."),
            Theorem("controlled-table-unique", "unique_tables_iff", "Uniqueness for arbitrary transition tables",
                "The table is unique exactly when every class containing a realized true successor is a singleton. An empty action type imposes no condition on the classes.",
                "Every eligible fiber is inhabited by the true successor. The two coordinate evaluations on the dependent product are surjective, so uniqueness of the whole product implies uniqueness in every fiber. Singleton eligible classes force equality entry by entry."),
            Entry("controlled-table-perm-update", "permUpdate", "Deterministic updates from permutations",
                "Take the underlying evaluation map of each action's permutation."),
            Entry("controlled-table-perm-tables", "PermTables", "Compatible permutation updates",
                "The compatible transition tables whose action maps are permutations."),
            Entry("controlled-table-class-perm", "ClassPerm", "Class-preserving permutations",
                "The permutations of states keeping each state's depth-d signature class unchanged."),
            Equivalence("controlled-table-postcomposition", "postCompositionEquiv", "Postcomposition by class-preserving permutations",
                "Each compatible permutation-valued table is uniquely the true table followed, for each action independently, by a permutation preserving every signature class.",
                "For each action, evaluate the candidate after the inverse true permutation. The signature criterion gives class preservation at every target. The inverse construction postcomposes the true table with these permutations."),
            Equivalence("controlled-table-perm-product", "permutationTableEquiv", "Independent permutations of classes",
                "Compatible permutation-valued tables are equivalent to one independent permutation of each true depth-d class for each action.",
                "Apply the existing domain-action stabilizer equivalence to the quotient projection. It restricts each class-preserving permutation to its fibers and joins the fiber permutations into the state permutation."),
            Theorem("controlled-table-perm-card", "card_perm_tables", "Number of compatible permutation tables",
                "For finite action and state types, multiply the factorials of every true signature class size, then raise that number to the size of the action type.",
                "Take the cardinalities of the dependent product and of the permutation types on each fiber."),
            Theorem("controlled-table-perm-unique", "unique_perm_tables_iff", "Uniqueness for permutation tables",
                "The permutation table is unique exactly when the action type is empty or the true depth-d signature is injective.",
                "When a class has two different states and an action exists, their swap can be postcomposed on just that action, producing a different compatible table. When signatures identify states, equal observed signatures force the same successor at every entry."))));

    private static DocumentBlock Entry(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Equivalence(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
